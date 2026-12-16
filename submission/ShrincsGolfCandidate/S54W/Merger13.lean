-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Cases12
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace Pair54.Local11
open P512S Finset P512P P512V P512K Row
open P512G (get al al_ok cnd mp)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_congr)
noncomputable section
variable {q : ℕ}

-- Recover the triangle indexed by (x,z) in the order used by dt_ix.
def unpack13 (s N : ℕ) (t : ℕ × ℕ) :=
  let k := t.1 * (s+1) - t.1 * (t.1-1) / 2 + t.2
  N >>> (144*k) % B7

def slots13 (R : P512K.T2) (a b : ℕ) :=
  get 0 (get [] R (min a 8)) (a+b-min a 8)

def rate13 (R : P512K.T2) : Tb4 := fun a b x z =>
  (unpack13 (a+b) (slots13 R a b) (x,z) : ℚ) / 2^40

def test13 (m : ℕ) (R : P512K.T2) (i : ℕ) : Bool :=
  al (fun j =>
    let s := i + j
    let N := get 0 (get [] R i) j
    let f := unpack13 s N
    cond (Nat.beq N (P512K.pk B7 (mp f (ix s)))) (al (fun t => Nat.ble (f t) m) (ix s)) false)
    (List.range (29-i))

theorem rows13 {m : ℕ} {R : P512K.T2} (h : ∀ i, i ≤ 8 → test13 m R i = true) :
    Rw2 m R (rate13 R) := by
  intro a b hab
  have v := al_ok (h (min a 8) (by omega)) (a+b-min a 8) (List.mem_range.mpr (by omega))
  dsimp only at v
  rw [show min a 8 + (a+b-min a 8) = a+b by omega] at v
  obtain ⟨eq,bnd⟩ := cnd v
  refine ⟨_,Nat.eq_of_beq_eq_true eq,fun x z hx => ?_⟩
  refine ⟨Nat.le_of_ble_eq_true (al_ok bnd (x,z) (ix_mem.mpr hx)),?_,?_⟩
  · unfold rate13; positivity
  · unfold rate13; rw [div_mul_cancel₀ _ (by positivity)]; exact le_rfl

noncomputable def far13 := rate13 Split.S14r
noncomputable def near13 := rate13 Split.S8r
theorem farRows : Rw2 (14 * 2^64) Split.Lcr.S far13 := by
  apply rows13
  intro i hi
  interval_cases i <;> decide +kernel
theorem nearRows : Rw2 (2^64) Split.Lcr.S8 near13 := by
  apply rows13
  intro i hi
  interval_cases i <;> decide +kernel

def joint13 := P512G.jT 8 29 Split.uJ Split.uJb
theorem jRows (a a' d : ℕ) (h : a + a' + d ≤ 28) :
    ∃ f : ℕ → ℕ, get 0 (get [] (get [] Split.Lcr.J (min a 8)) (min a' 8))
      (a+a'+d-min a 8-min a' 8) = P512K.pk B7 (P512G.tab (a+a'+d+1) f) ∧
      ∀ x ≤ a+a'+d, f x ≤ 2^64 ∧ 0 ≤ joint13 a a' d x ∧ joint13 a a' d x * 2^40 ≤ f x := by
  change ∃ f : ℕ → ℕ, get 0 (get [] (get [] Split.Jr _) _) _ = _ ∧ _
  rw [← Split.pack]
  exact ⟨_,rJ_ok _ _ h,fun x _ => ⟨(jI_s _ _ _ _ _ _).1,(jI_s _ _ _ _ _ _).2.1,(jI_s _ _ _ _ _ _).2.2.le⟩⟩

theorem kRows (a b x : ℕ) (h : a + b ≤ 28) (hx : x ≤ a + b) :
    k1Q PDW.KT a b x ≤ rd3 Split.Lcr.K1 a b x / (2^40 : ℚ) := by
  change _ ≤ (rd3 PWK.K1r a b x : ℚ) / _
  rw [← PWK.K1r_eq]
  exact (rK_ok _ h hx).le

open P512G (get_tab)
-- Specialize the stU proof to the two decoded arrays and the mixed joint law.
theorem rounded13 {S : St} {c : Ck} (V : ℕ → Tb4) (hq : q ≤ 28)
    (h : StOk q S Split.Lcr c) (e1 : ckS q S.n1.E = true) (e2 : ckS q S.n2.E = true)
    (a a' d H : ℕ) (hs : a + a' + d + H ≤ q) :
    ∑ x ∈ range (a+a'+d+1), joint13 a a' d x *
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
  obtain ⟨f, r, hf⟩ := jRows a a' d (by omega)
  have j1 : ∑ x ∈ range (a + a' + d + 1), joint13 a a' d x * b16 (14 / 16) (tabQ c.VX S.eV) x H (q - (a + a' + d) - H) ≤
      ((dt 144 (a + a' + d) (get 0 (get [] (get [] Split.Lcr.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) : ℕ) : ℚ) / 2 ^ (S.eV + 40) := by
    have hb : ∀ x H O, x + O + H ≤ q → b16 (14 / 16) (tabQ c.VX S.eV) x H O ≤ (g3 c.bX x O H : ℚ) / 2 ^ S.eV ∧ g3 c.bX x O H ≤ 2 ^ 74 := fun x H O hx => stB_ok h.bX b3 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
    have v : dt 144 (a + a' + d) (get 0 (get [] (get [] Split.Lcr.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) = ∑ x ∈ range (a + a' + d + 1), f x * g3 c.bX x (q - (a + a' + d) - H) H := by
      unfold rb P512K.sH
      nrm
      rw [r, get_tab _ _ (by omega), get_tab _ _ (by omega)]
      exact dt_tab B7e (fun x hx => (hf x hx).1) (fun x hx => (hb x H (q - (a + a' + d) - H) (by omega)).2) (by rw [B7e]; calc (a + a' + d + 1) * (2 ^ 64 * 2 ^ 74) ≤ 29 * (2 ^ 64 * 2 ^ 74) := by gcongr; omega
                                                                                                                            _ < 2 ^ 144 := by norm_num)
    rw [v, Nat.cast_sum, sum_div]
    refine sum_le_sum fun x hx => ?_
    have hx := Nat.lt_succ_iff.mp (mem_range.mp hx)
    obtain ⟨-, k0, k1⟩ := hf x hx
    have k1 : joint13 a a' d x ≤ f x / 2 ^ 40 := by rwa [le_div_iff₀ (by positivity)]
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

-- Both orientations use the same sum of fourteen second moments.
def square14 {Z : Type} [Fintype Z] [DecidableEq Z] (s rev : Bool)
    (M : Finset Z) (l : L16) (x z : ℕ) :=
  ∑ m ∈ M14 l, umean (Z → L16) fun r =>
    (if hs univ {l} r = x ∧ hs univ {m} r = z then
      (1229/1024 : ℚ) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) *
        Mix11.mass s M (if rev then m else l) r ^ 2

def square8 {Z : Type} [Fintype Z] [DecidableEq Z] (s : Bool)
    (M : Finset Z) (l : L16) (x z : ℕ) :=
  umean (Z → L16) fun r =>
    (if hs univ {l} r = x ∧ hs univ {l+8} r = z then
      (67664/65536 : ℚ) ^ (Fintype.card Z - x - z) else 0) * Mix11.mass s M l r ^ 2

structure Squares13 : Prop where
  far : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (s rev : Bool) (M : Finset Z)
    (l : L16) (x z : ℕ), Fintype.card Z ≤ 28 → x + z ≤ Fintype.card Z →
    square14 s rev M l x z ≤ far13 M.card (Fintype.card Z - M.card)
      (if rev then z else x) (if rev then x else z)
  near : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (s : Bool) (M : Finset Z)
    (l : L16) (x z : ℕ), Fintype.card Z ≤ 28 → x + z ≤ Fintype.card Z →
    square8 s M l x z ≤ near13 M.card (Fintype.card Z - M.card) x z

def mass16 (p : Fin q → Own1 16) (t : Own1 16) :=
  first1 (go := 8) (label (mark16 t)) p t

def weigh14 (G : Finset (Fin q)) (l : L16) (x z : ℕ) (m : L16) (r : Fin q → L16) :=
  if hs G {l} r = x ∧ hs G {m} r = z then
    (1229/1024 : ℚ) ^ (hs G {l+8} r + hs G {m+8} r) else 0

def weigh8 (G : Finset (Fin q)) (l : L16) (x z : ℕ) (e : ℚ) (r : Fin q → L16) :=
  if hs G {l} r = x ∧ hs G {l+8} r = z then e ^ (G.card - x - z) else 0

theorem far16 (sq : Squares13) (hi : q ≤ 28) (p : Fin q → Own1 16)
    (t : Own1 16) (rev : Bool) (l : L16) (x z : ℕ) (hx : x + z ≤ (c1G p t).card) :
    ∑ m ∈ M14 l, umean (Fin q → L16) (fun r => weigh14 (c1G p t) l x z m r *
      mass16 p t (if rev then m else l) r ^ 2) ≤
        far13 (s1A p t) (s1B p t) (if rev then z else x) (if rev then x else z) := by
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := sq.far (c1G p t) (label (mark16 t)) rev (own1 p t) l x z
    (by rw [cG]; omega) (by rwa [cG])
  unfold square14 at v
  simp only [← toG,card_own1,cG,cGB,hs_in] at v
  exact v

theorem near16 (sq : Squares13) (hi : q ≤ 28) (p : Fin q → Own1 16)
    (t : Own1 16) (l : L16) (x z : ℕ) (hx : x + z ≤ (c1G p t).card)
    {e : ℚ} (he : e ≤ 67664/65536) (h0 : 0 ≤ e) :
    umean (Fin q → L16) (fun r => weigh8 (c1G p t) l x z e r * mass16 p t l r ^ 2) ≤
      near13 (s1A p t) (s1B p t) x z := by
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := sq.near (c1G p t) (label (mark16 t)) (own1 p t) l x z
    (by rw [cG]; omega) (by rwa [cG])
  unfold square8 at v
  rw [← toG,card_own1,cG,cGB] at v
  simp only [hs_in] at v
  refine le_trans (umean_mono fun r => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) v
  unfold weigh8
  split_ifs
  · exact pow_le_pow_left₀ h0 he _
  · exact le_rfl

abbrev PairFn13 (q : ℕ) := (Fin q → Owner) → Owner → Owner → ℚ
def After13 (Φ : PairFn13 q) : Prop :=
  ∀ p t u r l m, back16 p t u r l m ≤ Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 u m)

theorem massDep (p : Fin q → Own1 16) (t : Own1 16) (l : L16) :
    Dep (c1G p t) (mass16 p t l) := by
  intro r r' e
  unfold mass16 first1
  rw [funext (fun i : c1G p t => e i.val i.property)]

theorem rest13 {Φ : PairFn13 q} {S : St} {c : Ck} {D : Dt1}
    (hi : q ≤ 28) (sq : Squares13) (back : After13 Φ)
    (h : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] Φ)
    (he : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 67664/65536)
    (p : Fin q → Own1 16) (t u : Own1 16) (l : L16)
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
    fun m r => mul_nonneg (Mix11.nonneg _ _ _ _) (Mix11.nonneg _ _ _ _)
  refine le_trans ?_ (sameG (Fintype.card_fin q) h p t l nn dep ?_ ?_)
  · refine sum_le_sum fun m _ => umean_mono fun r => ?_
    rw [different16 p ne,← en m]
    exact mul_le_mul_of_nonneg_left (back p t u r l m) (nn m r)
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

theorem mergeU13 {S : St} {c : Ck} (V : ℕ → Tb4)
    (hi : q ≤ 28) (sq : Squares13) (h : StOk q S Split.Lcr c)
    (sym : ckS q S.n1.E = true ∧ ckS q S.n2.E = true) (wt : WtOk S)
    {Φ : PairFn13 q} {Ψ : (Fin q → Owner) → Owner → ℚ}
    (inv : InvP q PDW.KT S Φ Ψ) (back : After13 Φ)
    (d : Layout 8 1) (p : Fin q → Own1 16) (t u : Own1 16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    future (U := 16) d rfl false p t u ≤ (mkD S c V).X.U (s1A p t) (s1A p u)
      ((c1G p t).card - s1A p t - s1A p u) (s1H p t) := by
  let D := mkD S c V
  have hI := Fintype.card_fin q
  obtain ⟨-,⟨g1,g2,g3,-⟩,m1,m2,-,-,k1,k2,k3,-⟩ := h.a
  have cv : HClo q (1382/1024) D.VX := ckH_ok k3 (by norm_num) (by norm_num) _
  have mv : MOK Φ D.VX := fun w y =>
    (inv.mV w y).trans (ckG_q g3 _ _ _ _ (st_le hI w y))
  have i2 : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] Φ := by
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
  refine merger16 d p ne hg hi cv ?_ ?_
  · intro l r
    have e' := back p t u r l l
    rw [(nx_eq u t l l).mpr ⟨⟨hg.1.symm,hg.2.symm⟩,rfl⟩] at e'
    have v := mv (fun i => nx1 (p i) (r i)) (nx1 t l)
    obtain ⟨a,b,c',-⟩ := state1 p t l r
    rw [a,b,c'] at v
    exact e'.trans v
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
    have v := rounded13 V hi h sym.1 sym.2 (s1A p t) (s1A p u) b (s1H p t) (by omega)
    rw [hb,← cO,← cH] at v
    rw [← cH]
    exact (add_le_add le_rfl (rest13 (c := c) hi sq back i2 e p t u l hg ne hb)).trans v

-- Leave the terminal values as parameters. ChkL describes exactly one middle step.
abbrev OwnFn13 (q : ℕ) := (Fin q → Owner) → Owner → ℚ
def Tower13 (q n : ℕ) (start finish : St) :=
  ∀ (F : PairFn13 q) (Y : OwnFn13 q), InvP q PDW.KT start F Y →
    InvP q PDW.KT finish (PWS.valP F Y n).1 (PWS.valP F Y n).2

theorem extend13 {n : ℕ} {A B C : St} {P : Par} (hi : q ≤ 28)
    (h : Tower13 q n A B) (step : PWS.ChkL q B C P) : Tower13 q (n+1) A C := by
  intro F Y t
  rw [PWS.valP]
  exact PWS.inv_step hi le_rfl (PWS.loc hi) step (Fintype.card_fin q) (h F Y t)

theorem twelve13 {A B C D E F G H I J K L M : St} {p q1 r s t u v w x y z k : Par}
    (hi : q ≤ 28)
    (steps : PWS.ChkL q A B p ∧ PWS.ChkL q B C q1 ∧ PWS.ChkL q C D r ∧
      PWS.ChkL q D E s ∧ PWS.ChkL q E F t ∧ PWS.ChkL q F G u ∧ PWS.ChkL q G H v ∧
      PWS.ChkL q H I w ∧ PWS.ChkL q I J x ∧ PWS.ChkL q J K y ∧ PWS.ChkL q K L z ∧
      PWS.ChkL q L M k) : Tower13 q 12 A M := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,l,m⟩ := steps
  have v0 : Tower13 q 0 A A := fun _ _ h => h
  have v1 := extend13 hi v0 a
  have v2 := extend13 hi v1 b
  have v3 := extend13 hi v2 c
  have v4 := extend13 hi v3 d
  have v5 := extend13 hi v4 e
  have v6 := extend13 hi v5 f
  have v7 := extend13 hi v6 g
  have v8 := extend13 hi v7 h
  have v9 := extend13 hi v8 i
  have v10 := extend13 hi v9 j
  have v11 := extend13 hi v10 l
  exact extend13 hi v11 m

noncomputable def terminal13 : ℕ → St
  | 2 => PDW.A91R2.S12
  | 3 => PDW.A91R3.S12
  | 4 => PDW.A91R4.S12
  | 5 => PDW.A91R5.S12
  | 6 => PDW.A91R6.S12
  | 7 => PDW.A91R7.S12
  | 8 => PDW.A91R8.S12
  | 9 => PDW.A91R9.S12
  | 10 => PDW.A91R10.S12
  | 11 => PDW.A91R11.S12
  | 12 => PDW.A91R12.S12
  | 13 => PDW.A91R13.S12
  | 14 => PDW.A91R14.S12
  | 15 => PDW.A91R15.S12
  | 16 => PDW.A91R16.S12
  | 17 => PDW.A91R17.S12
  | 18 => PDW.A91R18.S12
  | 19 => PDW.A91R19.S12
  | 20 => PDW.A91R20.S12
  | 21 => PDW.A91R21.S12
  | 22 => PDW.A91R22.S12
  | 23 => PDW.A91R23.S12
  | 24 => PDW.A91R24.S12
  | 25 => PDW.A91R25.S12
  | 26 => PDW.A91R26.S12
  | 27 => PDW.A91R27.S12
  | 28 => PDW.A91R28.S12
  | _ => PDW.A91R2.S12

theorem tower13 (lo : 2 ≤ q) (hi : q ≤ 28) :
    Tower13 q 12 (terminal13 q) (selected q 0).S := by
  interval_cases q
  · exact twelve13 hi Window.hMiddle2
  · exact twelve13 hi Window.hMiddle3
  · exact twelve13 hi Window.hMiddle4
  · exact twelve13 hi Window.hMiddle5
  · exact twelve13 hi Window.hMiddle6
  · exact twelve13 hi Window.hMiddle7
  · exact twelve13 hi Window.hMiddle8
  · exact twelve13 hi Window.hMiddle9
  · exact twelve13 hi Window.hMiddle10
  · exact twelve13 hi Window.hMiddle11
  · exact twelve13 hi Window.hMiddle12
  · exact twelve13 hi Window.hMiddle13
  · exact twelve13 hi Window.hMiddle14
  · exact twelve13 hi Window.hMiddle15
  · exact twelve13 hi Window.hMiddle16
  · exact twelve13 hi Window.hMiddle17
  · exact twelve13 hi Window.hMiddle18
  · exact twelve13 hi Window.hMiddle19
  · exact twelve13 hi Window.hMiddle20
  · exact twelve13 hi Window.hMiddle21
  · exact twelve13 hi Window.hMiddle22
  · exact twelve13 hi Window.hMiddle23
  · exact twelve13 hi Window.hMiddle24
  · exact twelve13 hi Window.hMiddle25
  · exact twelve13 hi Window.hMiddle26
  · exact twelve13 hi Window.hMiddle27
  · exact twelve13 hi Window.hMiddle28

theorem weights13 (lo : 2 ≤ q) (hi : q ≤ 28) : WtOk (selected q 0).S := by
  interval_cases q <;> constructor <;> decide +kernel

theorem split13 (lo : 2 ≤ q) (hi : q ≤ 28) :
    (selected q 0).B = Split.Lcr := by interval_cases q <;> rfl

def Tail13 (q : ℕ) :=
  ∃ (F : PairFn13 q) (Y : OwnFn13 q), InvP q PDW.KT (terminal13 q) F Y ∧
    After13 (PWS.valP F Y 12).1

theorem selectedU13 (lo : 2 ≤ q) (hi : q ≤ 28) (sq : Squares13) (tail : Tail13 q)
    (d : Layout 8 1) (p : Fin q → Own1 16) (t u : Own1 16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    future (U := 16) d rfl false p t u ≤ (hand q (selected q 0)).X.U (s1A p t) (s1A p u)
      ((c1G p t).card - s1A p t - s1A p u) (s1H p t) := by
  obtain ⟨F,Y,h,back⟩ := tail
  have hc := cuts (i := 0) lo hi (by decide)
  have st := hc.1
  rw [split13 lo hi] at st
  exact mergeU13 _ hi sq st (ck12 hc.2.2.1) (weights13 lo hi)
    (tower13 lo hi F Y h) back d p t u hg ne

set_option maxHeartbeats 500000
theorem layout16 : Layout 8 1 := ⟨Or.inl rfl,le_rfl,fun _ => rfl⟩


theorem layoutEq13 (lo : 2 ≤ q) (hi : q ≤ 28) :
    (selected q 0).groups = 8 ∧ (selected q 0).mult = 1 := by
  interval_cases q <;> exact ⟨rfl,rfl⟩

theorem cast13 {go g : ℕ} (h : go = 8 ∧ g = 1) (d : Layout go g)
    (e : g * (go * 2) = 16) (X : R1T)
    (v : SuffixLaw (U := 16) q layout16 rfl X) : SuffixLaw q d e X := by
  rcases h with ⟨rfl,rfl⟩
  exact v

structure Four13 (q : ℕ) (X : R1T) : Prop where
  o : ∀ (p : Fin q → Own1 16) t, future (U := 16) layout16 rfl true p t t ≤ X.MO (s1A p t) (s1B p t) (s1H p t)
  m : ∀ (p : Fin q → Own1 16) t, future (U := 16) layout16 rfl false p t t ≤ X.MT (s1A p t) (s1B p t) (s1H p t)
  h : ∀ (p : Fin q → Own1 16) (t t' : Own1 16), t.2.val % 4 = t'.2.val % 4 → ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) → future (U := 16) layout16 rfl false p t t' ≤
    (X.fH.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ ((c1L p t).card - (c1G p t).card - (c1G p t').card) * f.v ^ (q - (c1L p t).card)).sum +
      X.PH (s1A p t) (s1B p t) ((c1L p t).card - (c1G p t).card - (c1G p t').card) * X.PH (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card)
  d : ∀ (p : Fin q → Own1 16) (t t' : Own1 16), t.2.val % 4 ≠ t'.2.val % 4 → future (U := 16) layout16 rfl false p t t' ≤
    (X.fD.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ (s1H p t + s1H p t') * f.v ^ (q - (c1L p t).card - (c1L p t').card)).sum +
      X.PD (s1A p t) (s1B p t) (s1H p t) * X.PD (s1A p t') (s1B p t') (s1H p t')

theorem splitSuffix13 (lo : 2 ≤ q) (hi : q ≤ 28) (sq : Squares13) (tail : Tail13 q)
    (four : Four13 q (hand q (selected q 0)).X) :
    suffixOK q 0 lo hi (by decide) := by
  have v : SuffixLaw (U := 16) q layout16 rfl (hand q (selected q 0)).X :=
    ⟨four.o,four.m,selectedU13 lo hi sq tail layout16,four.h,four.d⟩
  exact cast13 (layoutEq13 lo hi) (layout lo hi (by decide : 0 < 3)) (shape lo hi (by decide : 0 < 3)) _ v

theorem raw16_13 (lo : 2 ≤ q) (hi : q ≤ 28) (sq : Squares13) (tail : Tail13 q)
    (four : Four13 q (hand q (selected q 0)).X) :
    Row.PairLe (Row.owners 0) q (Loss.units 320 (Window.source7 0 q).raw) :=
  pair12 (i := 0) lo hi (by decide : 0 < 3) (splitSuffix13 lo hi sq tail four)

end
end Pair54.Local11
namespace Pair54.Local11
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open P512G
/-- Each column consists of a coefficient followed by the counts in five
classes. Keep the executable list for the proposals in Grid15. -/
def gridColumn (len : Nat) : Nat → List (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List (List Nat)) (fun _ => [])
    (fun _ prev x =>
      [x % 2^160, (x >>> 160) % 8, (x >>> 163) % 8, (x >>> 166) % 8,
        (x >>> 169) % 8, (x >>> 172) % 8] :: prev (x >>> 175)) len

open Lean in
private def gridTable (label : Name) (table : T4) : Elab.Command.CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ label
  let L := fun t => mkApp (mkConst ``List [.zero]) t
  let ty := L (L (mkConst ``Nat))
  let encode := fun (column : List (List Nat)) => Id.run do
    let x := column.foldr (fun r z =>
      (r.headD 0) + (r.tail.foldr (fun a b => a + (b <<< 3)) z <<< 160)) 0
    if gridColumn column.length x != column then return Rl.ex column
    return mkApp2 (mkConst ``gridColumn) (mkRawNatLit column.length) (mkRawNatLit x)
  let value := Pair54.Flow.mkListLit (L ty) (table.map fun t => Pair54.Flow.mkListLit ty (t.map encode))
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := L (L ty),
      value := ShareCommon.shareCommon' value, hints := .regular 1, safety := .safe})
    compileDecls #[name]

run_cmd gridTable `DRaw (DLg 8 PR (grT Split.ranks0 [6,6,7,5] 1))
run_cmd gridTable `DSynth (DLg 8 PR (grT Split.ranks1 [5,6,7,5] 1))
theorem byOwner13 (G : List (List (List ℕ))) (D : T4) (len : D.length = 8)
    (ok : ∀ i, i < 8 → e3 (fL3 (BEg G i) (DLa PR)) (get [] D i) = true) :
    DLg 8 PR G = D := by
  apply List.ext_getElem (by rw [len]; simp only [DLg,tab,mp_eq,List.length_map,List.length_range])
  intro i hi hj
  have lt : i < 8 := len ▸ hj
  have h : get [] (DLg 8 PR G) i = get [] D i := by
    unfold DLg
    rw [get_tab _ _ lt]
    exact e3_eq _ _ (ok i lt)
  simpa only [get_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using h
theorem raw_grid : DLg 8 PRg (grT Split.ranks0 [6,6,7,5] 1) = DRaw := by
  rw [PR_eq, Split.grid0]
  apply byOwner13 _ _ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel
theorem syn_grid : DLg 8 PRg (grT Split.ranks1 [5,6,7,5] 1) = DSynth := by
  rw [PR_eq, Split.grid1]
  apply byOwner13 _ _ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 3000000
-- SS is a proposed common envelope for the two ordered rank laws.
open Finset P512S
noncomputable section
def farBook13 (SS : ℕ → P512K.T2) : Lf → P512K.T2 :=
  P512G.pk [(4,SS 4),(2,SS 2),(1,SS 1),(12,SS 12),(10,SS 10),(9,SS 9)]

def data13 (s : Bool) := if s then DSynth else DRaw

structure Grid13 (SS : ℕ → P512K.T2) : Prop where
  far : ∀ (s : Bool) (e : Lf), e ≠ 0 → e ≠ 8 →
    ∃ d, lv 0 (rA e) = d ∧ chS 8 29 28 512 Split.big P64 Q40
      (wX (rA e).val 1229 1024) (rA e).val d (data13 s) (farBook13 SS (rA e)) = true
  near : ∀ s, chS 8 29 28 512 Split.big P64 Q40 (wY 1024 1058) 8 0 (data13 s) (SS 8) = true
  total : ∀ a b x z : ℕ, a+b ≤ 28 → x+z ≤ a+b →
    ∑ e ∈ E14, t4 8 (farBook13 SS (rA e)) a b x z ≤ far13 a b x z
  opp : ∀ a b x z : ℕ, a+b ≤ 28 → x+z ≤ a+b →
    t4 8 (SS 8) a b x z ≤ near13 a b x z

theorem data_ok13 (s : Bool) :
    ∃ cp NT, CdOk (Mix11.dg s) cp NT ∧ DLg 8 PRg (grT NT cp 1) = data13 s := by
  cases s
  · exact ⟨_,_,cdRaw,raw_grid⟩
  · exact ⟨_,_,cdSynth,syn_grid⟩

variable {SS : ℕ → P512K.T2}
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr)
variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem oneFar13 (w : Grid13 SS) (s : Bool) (M : Finset Z) (l m : L16) (x z : ℕ)
    (h1 : m ≠ l) (h2 : m ≠ l+8) (hq : Fintype.card Z ≤ 28) (hx : x+z ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
      Mix11.mass s M l r ^ 2 * (1229/1024) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) ≤
      t4 8 (farBook13 SS (rA (dx l m))) M.card (Fintype.card Z - M.card) x z := by
  obtain ⟨cp,NT,hc,hD⟩ := data_ok13 s
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  obtain ⟨d,hd,ck⟩ := w.far s (dx l m) e0 e1
  rw [← Mix11.cardRank] at ck
  have := fin3 hc (e8 (dx l m) 0 e0 e1).2.2.2.1 hd hD (by norm_num) (by norm_num)
    (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l)
    (oX l m (1229/1024) 1) (oX_nonneg l m (by norm_num) zero_le_one)
    (oX_le h1 h2 (by norm_num) (by norm_num)) (Mix11.mass s M l)
    (Mix11.nonneg s M l) fun r => by rw [sA_0]; exact le_rfl
  rw [sA_0,sA_e,(dxc l m).1] at this
  simp only [oX_prod,one_pow,mul_one] at this
  exact this

theorem squares13 (w : Grid13 SS) : Squares13 where
  far Z _ _ s rev M l x z hq hx := by
    have cm := card_le_univ M
    refine le_trans ?_ (w.total _ _ _ _ (by omega) (by split_ifs <;> omega))
    rw [← sum14 l fun e => t4 8 (farBook13 SS (rA e)) M.card (Fintype.card Z-M.card)
      (if rev then z else x) (if rev then x else z)]
    refine sum_le_sum fun m hm => ?_
    cases rev
    · obtain ⟨a,b⟩ := mem14 hm
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) (oneFar13 w s M l m x z a b hq hx)
      simp only [Bool.false_eq_true,if_false]
      split_ifs <;> ring
    · obtain ⟨a,b⟩ := mem14 ((sym14 l m).mp hm)
      rw [dx_comm l m]
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) (oneFar13 w s M m l z x a b hq (by omega))
      simp only [if_true]
      rw [if_congr and_comm rfl rfl,add_comm (hs univ {l+8} r)]
      split_ifs <;> ring
  near Z _ _ s M l x y hq hx := by
    obtain ⟨cp,NT,hc,hD⟩ := data_ok13 s
    have ck := w.near s
    rw [← Mix11.cardRank] at ck
    have := fin3 hc (e := 8) (by decide) (by decide) hD (by norm_num) (by norm_num)
      (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l)
      (o8 l 1 (67664/65536)) (o8_nonneg l zero_le_one (by norm_num))
      (o8_le (by norm_num) (by norm_num)) (Mix11.mass s M l) (Mix11.nonneg s M l)
      fun r => by rw [s1_0]; exact le_rfl
    rw [s1_0,s1_8] at this
    have cm := card_le_univ M
    refine le_trans ?_ (w.opp _ _ _ _ (by omega) (by omega))
    unfold square8
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    split_ifs with c
    · rw [o8_prod,c.1,c.2,one_pow,one_mul,mul_comm]
    · ring


theorem checkedU13 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (w : Grid13 SS) (tail : Tail13 q)
    (p : Fin q → Own1 16) (t u : Own1 16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    future (U := 16) layout16 rfl false p t u ≤ (Row.hand q (Row.selected q 0)).X.U
      (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) (s1H p t) :=
  selectedU13 lo hi (squares13 w) tail layout16 p t u hg ne

open Row Window
open Loss (units)

-- Use the checked arithmetic at the same indices that price all nine windows.
def Remaining13 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, if i = 0 then Tail13 (j+1) ∧ Four13 (j+1) (hand (j+1) (selected (j+1) 0)).X
      else suffixOK (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))

theorem gates13 (w : Grid13 SS) (h : Remaining13) : Gates := by
  apply gates12
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  have a := s lo
  by_cases eq : i = 0
  · subst i
    rw [if_pos rfl] at a
    exact splitSuffix13 lo hj (squares13 w) a.1 a.2
  · rwa [if_neg eq] at a
end
end Pair54.Local11

-- The grid and all four leaf families share the same forced evaluator.
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11.Fan
open P512G P512K

/-! ### Fast kernel checkers and soundness proofs -/
section FastKernel
open Finset
noncomputable section

def fN2 {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Bool.rec (motive := fun _ => β) (k n) (k 0) (Nat.beq n 0)

theorem fN2_eq {β : Type} (n : ℕ) (k : ℕ → β) : fN2 n k = k n := by
  unfold fN2
  cases h : Nat.beq n 0 with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true h]

def fL2 {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (motive := fun _ => (List ℕ → β) → β) (fun k => k [])
    (fun a _ ih k => fN2 a fun a => ih fun l => k (a :: l)) l

theorem fL2_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : fL2 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change fN2 a (fun a => fL2 l fun l => k (a :: l)) = k (a :: l)
    rw [fN2_eq, ih]

def fLL2 {β : Type} (l : List (List ℕ)) : (List (List ℕ) → β) → β :=
  List.rec (motive := fun _ => (List (List ℕ) → β) → β) (fun k => k [])
    (fun a _ ih k => fL2 a fun a => ih fun l => k (a :: l)) l

theorem fLL2_eq {β : Type} (l : List (List ℕ)) (k : List (List ℕ) → β) : fLL2 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change fL2 a (fun a => fLL2 l fun l => k (a :: l)) = k (a :: l)
    rw [fL2_eq, ih]

theorem bool_rec_eq {α : Type} (f t : α) (b : Bool) :
    Bool.rec (motive := fun _ => α) f t b = if b = true then t else f := by
  cases b <;> rfl

theorem bool_rec_beq {α : Type} (f t : α) (a b : ℕ) :
    Bool.rec (motive := fun _ => α) f t (Nat.beq a b) = if a = b then t else f := by
  by_cases h : a = b <;> simp [bool_rec_eq, h]

theorem al_of_forall {α : Type} {f : α → Bool} {l : List α}
    (h : ∀ a ∈ l, f a = true) : al f l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (f a) (al f l) false = true
    rw [h a List.mem_cons_self]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

structure V8 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ

def V8.zero : V8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def V8.toList (v : V8) : List ℕ := [v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7]

def fV8 {β : Type} (v : V8) (k : V8 → β) : β :=
  V8.rec (fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    fN2 a0 fun a0 => fN2 a1 fun a1 => fN2 a2 fun a2 => fN2 a3 fun a3 =>
    fN2 a4 fun a4 => fN2 a5 fun a5 => fN2 a6 fun a6 => fN2 a7 fun a7 =>
    k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) v

theorem fV8_eq {β : Type} (v : V8) (k : V8 → β) : fV8 v k = k v := by
  cases v; dsimp only [fV8]; rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq]

def fLV8 {β : Type} (l : List V8) : (List V8 → β) → β :=
  List.rec (motive := fun _ => (List V8 → β) → β) (fun k => k [])
    (fun a _ ih k => fV8 a fun a => ih fun l => k (a :: l)) l

theorem fLV8_eq {β : Type} (l : List V8) (k : List V8 → β) : fLV8 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change fV8 a (fun a => fLV8 l fun l => k (a :: l)) = k (a :: l)
    rw [fV8_eq, ih]

def fLLV8 {β : Type} (l : List (List V8)) : (List (List V8) → β) → β :=
  List.rec (motive := fun _ => (List (List V8) → β) → β) (fun k => k [])
    (fun a _ ih k => fLV8 a fun a => ih fun l => k (a :: l)) l

theorem fLLV8_eq {β : Type} (l : List (List V8)) (k : List (List V8) → β) : fLLV8 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change fLV8 a (fun a => fLLV8 l fun l => k (a :: l)) = k (a :: l)
    rw [fLV8_eq, ih]

def V8.getA (v : V8) (a : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) v.v7 v.v6 (Nat.beq a 6))
      (Bool.rec (motive := fun _ => ℕ) v.v5 v.v4 (Nat.beq a 4))
      (Nat.ble a 5))
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) v.v3 v.v2 (Nat.beq a 2))
      (Bool.rec (motive := fun _ => ℕ) v.v1 v.v0 (Nat.beq a 0))
      (Nat.ble a 1))
    (Nat.ble a 3)

theorem V8.getA_eq (v : V8) {a : ℕ} (ha : a < 8) : v.getA a = P512G.get 0 v.toList a := by
  cases v; interval_cases a <;> rfl

def bcO8V (x y : V8) : V8 :=
  ⟨Nat.mul x.v0 y.v0,
   Nat.add (Nat.mul x.v0 y.v1) (Nat.mul x.v1 y.v0),
   Nat.add (Nat.add (Nat.mul x.v0 y.v2) (Nat.mul 2 (Nat.mul x.v1 y.v1))) (Nat.mul x.v2 y.v0),
   Nat.add (Nat.add (Nat.mul x.v0 y.v3) (Nat.mul 3 (Nat.add (Nat.mul x.v1 y.v2) (Nat.mul x.v2 y.v1)))) (Nat.mul x.v3 y.v0),
   Nat.add (Nat.add (Nat.add (Nat.mul x.v0 y.v4) (Nat.mul 4 (Nat.add (Nat.mul x.v1 y.v3) (Nat.mul x.v3 y.v1)))) (Nat.mul 6 (Nat.mul x.v2 y.v2))) (Nat.mul x.v4 y.v0),
   Nat.add (Nat.add (Nat.add (Nat.mul x.v0 y.v5) (Nat.mul 5 (Nat.add (Nat.mul x.v1 y.v4) (Nat.mul x.v4 y.v1)))) (Nat.mul 10 (Nat.add (Nat.mul x.v2 y.v3) (Nat.mul x.v3 y.v2)))) (Nat.mul x.v5 y.v0),
   Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul x.v0 y.v6) (Nat.mul 6 (Nat.add (Nat.mul x.v1 y.v5) (Nat.mul x.v5 y.v1)))) (Nat.mul 15 (Nat.add (Nat.mul x.v2 y.v4) (Nat.mul x.v4 y.v2)))) (Nat.mul 20 (Nat.mul x.v3 y.v3))) (Nat.mul x.v6 y.v0),
   Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul x.v0 y.v7) (Nat.mul 7 (Nat.add (Nat.mul x.v1 y.v6) (Nat.mul x.v6 y.v1)))) (Nat.mul 21 (Nat.add (Nat.mul x.v2 y.v5) (Nat.mul x.v5 y.v2)))) (Nat.mul 35 (Nat.add (Nat.mul x.v3 y.v4) (Nat.mul x.v4 y.v3)))) (Nat.mul x.v7 y.v0)⟩

def add8V (a b : V8) : V8 :=
  ⟨Nat.add a.v0 b.v0, Nat.add a.v1 b.v1, Nat.add a.v2 b.v2, Nat.add a.v3 b.v3,
   Nat.add a.v4 b.v4, Nat.add a.v5 b.v5, Nat.add a.v6 b.v6, Nat.add a.v7 b.v7⟩

def sub8V (a b : V8) : V8 :=
  ⟨Nat.sub a.v0 b.v0, Nat.sub a.v1 b.v1, Nat.sub a.v2 b.v2, Nat.sub a.v3 b.v3,
   Nat.sub a.v4 b.v4, Nat.sub a.v5 b.v5, Nat.sub a.v6 b.v6, Nat.sub a.v7 b.v7⟩

theorem bcP_eq_bcO {n : ℕ} (hn : n ≤ 30) (g h : List ℕ) : bcP n g h = bcO n g h := by
  unfold bcP
  rw [fL_eq, fL_eq, cond_ble, fN_eq]
  split_ifs with c
  · have hlen1 : (upk TS n (Nat.mul (hrn TS (scL n g)) (hrn TS (scL n h)))).length = n := by
      unfold upk tab; rw [mp_eq, List.length_map, List.length_range]
    have hlen2 : (bcO n g h).length = n := by
      unfold bcO tab; rw [mp_eq, List.length_map, List.length_range]
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun m hm1 hm2 => ?_
    have hm : m < n := hlen1 ▸ hm1
    have eq1 : (upk TS n (Nat.mul (hrn TS (scL n g)) (hrn TS (scL n h))))[m] =
        P512G.get 0 (upk TS n (hrn TS (scL n g) * hrn TS (scL n h))) m := by
      rw [get_eq, List.getD_eq_getElem _ _ (by simpa only [Nat.mul_eq] using hm1)]; rfl
    have eq2 : (bcO n g h)[m] = P512G.get 0 (bcO n g h) m := by
      rw [get_eq, List.getD_eq_getElem _ _ hm2]
    rw [eq1, eq2, upk_ok hn g h c hm]
    unfold bcO
    rw [get_tab 0 _ hm, an_eq, sumR, zero_add]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp only [Nat.mul_eq, Nat.sub_eq]
    rw [ch_eq m (by omega) k hk']
  · rfl

theorem bcO8V_eq (x y : V8) {a : ℕ} (ha : a < 8) :
    (bcO8V x y).getA a = P512G.get 0 (bcO 8 x.toList y.toList) a := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  unfold bcO
  rw [get_tab 0 _ ha, an_eq, sumR, zero_add]
  have hterm : ∀ k ∈ range (a + 1),
      Nat.mul (P512G.ch a k)
        (Nat.mul (P512G.get 0 [x0, x1, x2, x3, x4, x5, x6, x7] k) (P512G.get 0 [y0, y1, y2, y3, y4, y5, y6, y7] (Nat.sub a k))) =
      a.choose k * (P512G.get 0 [x0, x1, x2, x3, x4, x5, x6, x7] k * P512G.get 0 [y0, y1, y2, y3, y4, y5, y6, y7] (a - k)) := by
    intro k hk; simp only [Nat.mul_eq, Nat.sub_eq]; rw [ch_eq a (by omega) k (mem_range.mp hk)]
  dsimp only [V8.toList]
  rw [sum_congr rfl hterm, V8.getA_eq _ ha]
  interval_cases a <;>
    (simp only [sum_range_succ, sum_range_zero, zero_add, get_eq, V8.toList, bcO8V,
       List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Nat.mul_eq];
     norm_num [Nat.choose]; try ring)

theorem add8V_eq (x y : V8) {a : ℕ} (ha : a < 8) :
    (add8V x y).getA a = x.getA a + y.getA a := by
  cases x; cases y; interval_cases a <;> rfl

theorem sub8V_eq (x y : V8) {a : ℕ} (ha : a < 8) :
    (sub8V x y).getA a = x.getA a - y.getA a := by
  cases x; cases y; interval_cases a <;> rfl

theorem bcP_one_right {n : ℕ} (hn : n ≤ 30) (x : List ℕ) (hx : x.length = n) :
    bcP n x (onL n) = x := by
  rw [bcP_eq_bcO hn]
  have hlen : (bcO n x (onL n)).length = n := by
    unfold bcO tab; rw [mp_eq, List.length_map, List.length_range]
  refine List.ext_getElem (hlen.trans hx.symm) fun m hm1 hm2 => ?_
  have hm : m < n := hlen ▸ hm1
  have e1 : (bcO n x (onL n))[m] = P512G.get 0 (bcO n x (onL n)) m := by
    rw [get_eq, List.getD_eq_getElem _ _ hm1]
  have e2 : x[m] = P512G.get 0 x m := by rw [get_eq, List.getD_eq_getElem _ _ hm2]
  rw [e1, e2]; unfold bcO onL
  rw [get_tab 0 _ hm, an_eq, sumR, zero_add]
  rw [sum_eq_single m]
  · simp only [Nat.mul_eq, Nat.sub_eq, Nat.sub_self]
    rw [ch_eq m (by omega) m (by omega), Nat.choose_self, get_tab 0 _ (by omega : 0 < n)]
    simp
  · intro k hk hne
    have hk' := mem_range.mp hk
    simp only [Nat.mul_eq, Nat.sub_eq]
    rw [get_tab 0 _ (by omega : m - k < n), cond_beq, if_neg (by omega)]; simp
  · intro h; exact absurd (mem_range.mpr (by omega)) h

theorem bcP_one_left {n : ℕ} (hn : n ≤ 30) (y : List ℕ) (hy : y.length = n) :
    bcP n (onL n) y = y := by
  rw [bcP_eq_bcO hn]
  have hlen : (bcO n (onL n) y).length = n := by
    unfold bcO tab; rw [mp_eq, List.length_map, List.length_range]
  refine List.ext_getElem (hlen.trans hy.symm) fun m hm1 hm2 => ?_
  have hm : m < n := hlen ▸ hm1
  have e1 : (bcO n (onL n) y)[m] = P512G.get 0 (bcO n (onL n) y) m := by
    rw [get_eq, List.getD_eq_getElem _ _ hm1]
  have e2 : y[m] = P512G.get 0 y m := by rw [get_eq, List.getD_eq_getElem _ _ hm2]
  rw [e1, e2]; unfold bcO onL
  rw [get_tab 0 _ hm, an_eq, sumR, zero_add]
  rw [sum_eq_single 0]
  · simp only [Nat.mul_eq, Nat.sub_eq, Nat.sub_zero]
    rw [ch_eq m (by omega) 0 (by omega), Nat.choose_zero_right, get_tab 0 _ (by omega : 0 < n)]
    simp
  · intro k hk hne
    have hk' := mem_range.mp hk
    simp only [Nat.mul_eq, Nat.sub_eq]
    rw [get_tab 0 _ (by omega : k < n), cond_beq, if_neg hne]; simp
  · intro h; exact absurd (mem_range.mpr (by omega)) h

def evalG1 (w1 w2 w3 w4 w5 w7 w8 w9 w10 : ℕ) (use2 : Bool) (t1 : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun v1 t2 _ =>
    let a1 := Nat.mul v1 w1
  List.rec (motive := fun _ => ℕ) a1 (fun v2 t3 _ =>
    let a2 := Nat.add a1 (Nat.mul v2 w2)
  List.rec (motive := fun _ => ℕ) a2 (fun v3 t4 _ =>
    let a3 := Nat.add a2 (Nat.mul v3 w3)
  List.rec (motive := fun _ => ℕ) a3 (fun v4 t5 _ =>
    let a4 := Nat.add a3 (Nat.mul v4 w4)
  List.rec (motive := fun _ => ℕ) a4 (fun v5 t6 _ =>
    let a5 := Nat.add a4 (Nat.mul v5 w5)
    Bool.rec (motive := fun _ => ℕ) a5
      (List.rec (motive := fun _ => ℕ) a5 (fun _ t7 _ =>
       List.rec (motive := fun _ => ℕ) a5 (fun v7 t8 _ =>
         let a7 := Nat.add a5 (Nat.mul v7 w7)
       List.rec (motive := fun _ => ℕ) a7 (fun v8 t9 _ =>
         let a8 := Nat.add a7 (Nat.mul v8 w8)
       List.rec (motive := fun _ => ℕ) a8 (fun v9 t10 _ =>
         let a9 := Nat.add a8 (Nat.mul v9 w9)
       List.rec (motive := fun _ => ℕ) a9 (fun v10 _ _ =>
         Nat.add a9 (Nat.mul v10 w10))
       t10) t9) t8) t7) t6)
      use2)
  t5) t4) t3) t2) t1

theorem evalG1_false_eq (w1 w2 w3 w4 w5 w7 w8 w9 w10 : ℕ) (g : List ℕ) :
    evalG1 w1 w2 w3 w4 w5 w7 w8 w9 w10 false g.tail =
    P512G.get 0 g 1 * w1 + P512G.get 0 g 2 * w2 + P512G.get 0 g 3 * w3 + P512G.get 0 g 4 * w4 + P512G.get 0 g 5 * w5 := by
  rcases g with _ | ⟨_, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _⟩⟩⟩⟩⟩⟩ <;>
    (simp only [evalG1, get_eq, List.tail_nil, List.tail_cons, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_eq, Nat.mul_eq]; try ring)

theorem evalG1_true_eq (w1 w2 w3 w4 w5 w7 w8 w9 w10 : ℕ) (g : List ℕ) :
    evalG1 w1 w2 w3 w4 w5 w7 w8 w9 w10 true g.tail =
    P512G.get 0 g 1 * w1 + P512G.get 0 g 2 * w2 + P512G.get 0 g 3 * w3 + P512G.get 0 g 4 * w4 + P512G.get 0 g 5 * w5 +
    P512G.get 0 g 7 * w7 + P512G.get 0 g 8 * w8 + P512G.get 0 g 9 * w9 + P512G.get 0 g 10 * w10 := by
  rcases g with _ | ⟨_, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (simp only [evalG1, get_eq, List.tail_nil, List.tail_cons, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_eq, Nat.mul_eq]; try ring)

def xT8VGo (Φ : List ℕ → ℕ) (G : List (List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → V8 :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → V8)
    (fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      fN2 a0 fun a0 => fN2 a1 fun a1 => fN2 a2 fun a2 => fN2 a3 fun a3 =>
      fN2 a4 fun a4 => fN2 a5 fun a5 => fN2 a6 fun a6 => fN2 a7 fun a7 =>
      ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩)
    (fun g _ ih a0 a1 a2 a3 a4 a5 a6 a7 =>
      List.rec (motive := fun _ => V8) (ih a0 a1 a2 a3 a4 a5 a6 a7)
        (fun n t1 _ =>
          Bool.rec (motive := fun _ => V8)
            (fN2 (Φ t1) fun p =>
             fN2 (Nat.mul n p) fun np1 =>
             fN2 (Nat.mul np1 p) fun np2 =>
             fN2 (Nat.mul np2 p) fun np3 =>
             fN2 (Nat.mul np3 p) fun np4 =>
             fN2 (Nat.mul np4 p) fun np5 =>
             fN2 (Nat.mul np5 p) fun np6 =>
             ih (Nat.add a0 n) (Nat.add a1 np1) (Nat.add a2 np2) (Nat.add a3 np3)
                (Nat.add a4 np4) (Nat.add a5 np5) (Nat.add a6 np6) (Nat.add a7 (Nat.mul np6 p)))
            (ih a0 a1 a2 a3 a4 a5 a6 a7)
            (Nat.beq n 0))
        g)
    G

def xT8V (Φ : List ℕ → ℕ) (G : List (List ℕ)) : V8 :=
  xT8VGo Φ G 0 0 0 0 0 0 0 0

theorem xT8VGo_nil (Φ : List ℕ → ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    xT8VGo Φ [] a0 a1 a2 a3 a4 a5 a6 a7 = ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := by
  dsimp only [xT8VGo]; rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq]

theorem xT8VGo_eq (Φ₁ Φ₂ : List ℕ → ℕ) (hΦ : ∀ g, Φ₁ g.tail = Φ₂ g) (G : List (List ℕ))
    (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) {a : ℕ} (ha : a < 8) :
    (xT8VGo Φ₁ G a0 a1 a2 a3 a4 a5 a6 a7).getA a =
    (V8.mk a0 a1 a2 a3 a4 a5 a6 a7).getA a + (G.map fun g => P512G.get 0 g 0 * Φ₂ g ^ a).sum := by
  induction G generalizing a0 a1 a2 a3 a4 a5 a6 a7 with
  | nil => rw [xT8VGo_nil]; simp
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons]
    cases g with
    | nil =>
      change (xT8VGo Φ₁ gs a0 a1 a2 a3 a4 a5 a6 a7).getA a = _
      rw [ih]; simp [P512G.get]
    | cons n t1 =>
      change (Bool.rec (motive := fun _ => V8)
        (fN2 (Φ₁ t1) fun p => fN2 (Nat.mul n p) fun np1 => fN2 (Nat.mul np1 p) fun np2 =>
         fN2 (Nat.mul np2 p) fun np3 => fN2 (Nat.mul np3 p) fun np4 => fN2 (Nat.mul np4 p) fun np5 =>
         fN2 (Nat.mul np5 p) fun np6 =>
         xT8VGo Φ₁ gs (Nat.add a0 n) (Nat.add a1 np1) (Nat.add a2 np2) (Nat.add a3 np3)
           (Nat.add a4 np4) (Nat.add a5 np5) (Nat.add a6 np6) (Nat.add a7 (Nat.mul np6 p)))
        (xT8VGo Φ₁ gs a0 a1 a2 a3 a4 a5 a6 a7) (Nat.beq n 0)).getA a = _
      rw [bool_rec_eq]
      split_ifs with h0
      · have hn0 : n = 0 := Nat.eq_of_beq_eq_true h0
        rw [ih, hn0]; simp [P512G.get]
      · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, ih]
        have hp : Φ₁ t1 = Φ₂ (n :: t1) := hΦ (n :: t1)
        have hhd : P512G.get 0 (n :: t1) 0 = n := rfl
        rw [hp, hhd, V8.getA_eq _ ha, V8.getA_eq _ ha]
        interval_cases a <;>
          (simp only [get_eq, V8.toList, List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Nat.mul_eq]; ring)

theorem xT8V_eq (Φ₁ Φ₂ : List ℕ → ℕ) (hΦ : ∀ g, Φ₁ g.tail = Φ₂ g) (G : List (List ℕ))
    {a : ℕ} (ha : a < 8) : (xT8V Φ₁ G).getA a = P512G.get 0 (xT 8 Φ₂ G) a := by
  unfold xT8V xT
  rw [xT8VGo_eq Φ₁ Φ₂ hΦ G 0 0 0 0 0 0 0 0 ha, xG_eq _ _ _ _ _ ha]
  have hz1 : (V8.mk 0 0 0 0 0 0 0 0).getA a = 0 := by interval_cases a <;> rfl
  have hz2 : P512G.get 0 z12 a = 0 := by interval_cases a <;> rfl
  rw [hz1, hz2]

def cTMatV (m : ℕ) (Φ Ψ : List ℕ → ℕ) (C : T4) (acc0 : List (List V8)) : List (List V8) :=
  List.rec (motive := fun _ => List (List V8) → List (List V8)) (fun acc => acc)
    (fun r _ ih acc =>
      fLV8 (tab m fun i => Bool.rec (xT8V Φ (P512G.get [] r i)) V8.zero (Nat.beq i 0)) fun xs =>
      fLV8 (tab m fun j => Bool.rec (xT8V Ψ (P512G.get [] r j)) V8.zero (Nat.beq j 0)) fun ys =>
      let acc' := tab m fun i =>
        Bool.rec
          (let xi := P512G.get V8.zero xs i
           let acci := P512G.get [] acc i
           tab m fun j =>
             Bool.rec (add8V (P512G.get V8.zero acci j) (bcO8V xi (P512G.get V8.zero ys j))) V8.zero (Nat.beq j 0))
          [] (Nat.beq i 0)
      fLLV8 acc' ih)
    C acc0

theorem cTMatV_eq (m : ℕ) (Φ₁ Φ₂ Ψ₁ Ψ₂ : List ℕ → ℕ)
    (hΦ : ∀ g, Φ₁ g.tail = Φ₂ g) (hΨ : ∀ g, Ψ₁ g.tail = Ψ₂ g)
    (C : T4) (accV : List (List V8)) (accL : List ℕ) {i j : ℕ}
    (hi0 : i ≠ 0) (hi : i < m) (hj0 : j ≠ 0) (hj : j < m)
    (hacc : ∀ a < 8, (P512G.get V8.zero (P512G.get [] accV i) j).getA a = P512G.get 0 accL a) :
    ∀ a < 8, (P512G.get V8.zero (P512G.get [] (cTMatV m Φ₁ Ψ₁ C accV) i) j).getA a =
      P512G.get 0 (cT 8 i j Φ₂ Ψ₂ C accL) a := by
  induction C generalizing accV accL with
  | nil => exact hacc
  | cons r C ih =>
    change ∀ a < 8, (P512G.get V8.zero (P512G.get [] (fLV8 _ fun xs => fLV8 _ fun ys => fLLV8 _ (cTMatV m Φ₁ Ψ₁ C)) i) j).getA a = _
    simp only [fLV8_eq, fLLV8_eq]
    have hcT : cT 8 i j Φ₂ Ψ₂ (r :: C) accL =
        cT 8 i j Φ₂ Ψ₂ C (tab 8 fun a => Nat.add (P512G.get 0 accL a) (P512G.get 0 (bcP 8 (xT 8 Φ₂ (P512G.get [] r i)) (xT 8 Ψ₂ (P512G.get [] r j))) a)) :=
      (fL_eq _ _).trans ((fL_eq _ _).trans ((fL_eq _ _).trans (fL_eq _ _)))
    rw [hcT]
    refine ih _ _ fun a ha => ?_
    rw [get_tab [] _ hi, bool_rec_eq, if_neg (by intro h; exact hi0 (Nat.eq_of_beq_eq_true h))]
    rw [get_tab V8.zero _ hj, bool_rec_eq, if_neg (by intro h; exact hj0 (Nat.eq_of_beq_eq_true h))]
    rw [get_tab V8.zero _ hi, bool_rec_eq, if_neg (by intro h; exact hi0 (Nat.eq_of_beq_eq_true h))]
    rw [get_tab V8.zero _ hj, bool_rec_eq, if_neg (by intro h; exact hj0 (Nat.eq_of_beq_eq_true h))]
    rw [add8V_eq _ _ ha, hacc a ha, get_tab 0 _ ha, Nat.add_eq]
    refine congrArg (P512G.get 0 accL a + ·) ?_
    rw [bcO8V_eq _ _ ha, bcP_eq_bcO (by norm_num)]
    have hbc : bcP 8 (xT8V Φ₁ (P512G.get [] r i)).toList (xT8V Ψ₁ (P512G.get [] r j)).toList =
        bcP 8 (xT 8 Φ₂ (P512G.get [] r i)) (xT 8 Ψ₂ (P512G.get [] r j)) :=
      bcP_congr (fun k hk => by rw [← V8.getA_eq _ hk, xT8V_eq Φ₁ Φ₂ hΦ _ hk])
                (fun k hk => by rw [← V8.getA_eq _ hk, xT8V_eq Ψ₁ Ψ₂ hΨ _ hk])
    rw [bcP_eq_bcO (by norm_num), bcP_eq_bcO (by norm_num)] at hbc
    exact congrArg (fun l => P512G.get 0 l a) hbc

def oTMatV (m : ℕ) (Φ Ψ : List ℕ → ℕ) (C : List T4) : List (List V8) :=
  let z := tab m fun _ => tab m fun _ => V8.zero
  fLLV8 (cTMatV m Φ Ψ (P512G.get [] C 0) z) fun c0 =>
  fLLV8 (cTMatV m Φ Ψ (P512G.get [] C 1) z) fun c1 =>
  tab m fun i =>
    Bool.rec
      (let c0i := P512G.get [] c0 i
       let c1i := P512G.get [] c1 i
       tab m fun j => Bool.rec (sub8V (P512G.get V8.zero c0i j) (P512G.get V8.zero c1i j)) V8.zero (Nat.beq j 0))
      [] (Nat.beq i 0)

theorem oTMatV_eq (m : ℕ) (Φ₁ Φ₂ Ψ₁ Ψ₂ : List ℕ → ℕ)
    (hΦ : ∀ g, Φ₁ g.tail = Φ₂ g) (hΨ : ∀ g, Ψ₁ g.tail = Ψ₂ g)
    (C : List T4) {i j : ℕ} (hi0 : i ≠ 0) (hi : i < m) (hj0 : j ≠ 0) (hj : j < m)
    {a : ℕ} (ha : a < 8) :
    (P512G.get V8.zero (P512G.get [] (oTMatV m Φ₁ Ψ₁ C) i) j).getA a = P512G.get 0 (oT 8 i j Φ₂ Ψ₂ C) a := by
  unfold oTMatV oT sbL
  rw [fLLV8_eq, fLLV8_eq, fL_eq, fL_eq, get_tab 0 _ ha]
  rw [get_tab [] _ hi, bool_rec_eq, if_neg (by intro h; exact hi0 (Nat.eq_of_beq_eq_true h))]
  rw [get_tab V8.zero _ hj, bool_rec_eq, if_neg (by intro h; exact hj0 (Nat.eq_of_beq_eq_true h))]
  rw [sub8V_eq _ _ ha, Nat.sub_eq]
  have hz : ∀ k < 8, (P512G.get V8.zero (P512G.get [] (tab m fun _ => tab m fun _ => V8.zero) i) j).getA k = P512G.get 0 z12 k := by
    intro k hk; rw [get_tab [] _ hi, get_tab V8.zero _ hj]; interval_cases k <;> rfl
  rw [cTMatV_eq m Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ hΨ (P512G.get [] C 0) _ z12 hi0 hi hj0 hj hz a ha]
  rw [cTMatV_eq m Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ hΨ (P512G.get [] C 1) _ z12 hi0 hi hj0 hj hz a ha]

structure K8V where
  k00 : List (V8 × List ℕ)
  k01 : List (V8 × List ℕ)
  k02 : List (V8 × List ℕ)
  k03 : List (V8 × List ℕ)
  k10 : List (V8 × List ℕ)
  k11 : List (V8 × List ℕ)
  k12 : List (V8 × List ℕ)
  k13 : List (V8 × List ℕ)

def fVP {β : Type} (l : List (V8 × List ℕ)) : (List (V8 × List ℕ) → β) → β :=
  List.rec (motive := fun _ => (List (V8 × List ℕ) → β) → β) (fun k => k [])
    (fun p _ ih k => Prod.rec (fun o F => fV8 o fun o => fL2 F fun F => ih fun l => k ((o, F) :: l)) p) l

theorem fVP_eq {β : Type} (l : List (V8 × List ℕ)) (k : List (V8 × List ℕ) → β) : fVP l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨o, F⟩
    change fV8 o (fun o => fL2 F fun F => fVP l fun l => k ((o, F) :: l)) = k ((o, F) :: l)
    rw [fV8_eq, fL2_eq, ih]

def fK8V {β : Type} (x : K8V) (k : K8V → β) : β :=
  K8V.rec (fun a0 a1 a2 a3 b0 b1 b2 b3 =>
    fVP a0 fun a0 => fVP a1 fun a1 => fVP a2 fun a2 => fVP a3 fun a3 =>
    fVP b0 fun b0 => fVP b1 fun b1 => fVP b2 fun b2 => fVP b3 fun b3 =>
    k ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩) x

theorem fK8V_eq {β : Type} (x : K8V) (k : K8V → β) : fK8V x k = k x := by
  cases x; dsimp only [fK8V]; rw [fVP_eq, fVP_eq, fVP_eq, fVP_eq, fVP_eq, fVP_eq, fVP_eq, fVP_eq]

def kyGoJV (d lnA ii : ℕ) (lnLvs sh shSd0i : List ℕ) (sde : List (List ℕ))
    (oG2SSR oG2SRS : List V8) (oMat : List (List V8)) (n : ℕ) :
    List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) × List (V8 × List ℕ) :=
  Nat.rec (motive := fun _ => List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) × List (V8 × List ℕ))
    (fun k00 k10 => (k00, k10))
    (fun j' ih k00 k10 =>
      let sg := Nat.mod (Nat.add lnA (Nat.add (P512G.get 0 lnLvs ii) (P512G.get 0 lnLvs j'))) 2
      let o := Bool.rec
                 (Bool.rec (P512G.get V8.zero (P512G.get [] oMat ii) j') (P512G.get V8.zero oG2SRS j') (Nat.beq ii 0))
                 (P512G.get V8.zero oG2SSR ii) (Nat.beq j' 0)
      fL2 (Bool.rec (bcP 29 shSd0i (P512G.get [] sde j')) sh (Nat.beq d 3)) fun F =>
      Bool.rec (ih k00 ((o, F) :: k10)) (ih ((o, F) :: k00) k10) (Nat.beq sg 0))
    n

def kyGoIV (d m lnA : ℕ) (lnLvs sh : List ℕ) (shSd0 sde : List (List ℕ))
    (oG2SSR oG2SRS : List V8) (oMat : List (List V8)) (n : ℕ) :
    List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) × List (V8 × List ℕ) :=
  Nat.rec (motive := fun _ => List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) × List (V8 × List ℕ))
    (fun k00 k10 => (k00, k10))
    (fun i' ih k00 k10 =>
      Prod.rec (fun k00' k10' => ih k00' k10')
        (kyGoJV d lnA i' lnLvs sh (P512G.get [] shSd0 i') sde oG2SSR oG2SRS oMat m k00 k10))
    n

def kyGoC12V (d lnA : ℕ) (fG1SS fG1SR : List ℕ → ℕ) (lnLvs sh shSx0 sxe : List ℕ)
    (shSd0 sde : List (List ℕ)) (G1 : List (List (List ℕ))) (n : ℕ) :
    List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) →
    List (V8 × List ℕ) × List (V8 × List ℕ) × List (V8 × List ℕ) × List (V8 × List ℕ) :=
  Nat.rec (motive := fun _ => List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) → List (V8 × List ℕ) →
    List (V8 × List ℕ) × List (V8 × List ℕ) × List (V8 × List ℕ) × List (V8 × List ℕ))
    (fun k01 k11 k02 k12 => (k01, k11, k02, k12))
    (fun i' ih k01 k11 k02 k12 =>
      let sg := Nat.mod (Nat.succ (Nat.add lnA (P512G.get 0 lnLvs i'))) 2
      let o1 := xT8V fG1SS (P512G.get [] G1 i')
      fL2 (Bool.rec (bcP 29 (P512G.get [] shSd0 i') sxe) sh (Nat.beq d 3)) fun F1 =>
      let o2 := xT8V fG1SR (P512G.get [] G1 i')
      fL2 (Bool.rec (bcP 29 shSx0 (P512G.get [] sde i')) sh (Nat.beq d 3)) fun F2 =>
      Bool.rec
        (ih k01 ((o1, F1) :: k11) k02 ((o2, F2) :: k12))
        (ih ((o1, F1) :: k01) k11 ((o2, F2) :: k02) k12)
        (Nat.beq sg 0))
    n

def kyGoAsV (U : List ℕ) (d m nAs : ℕ)
    (fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS : List ℕ → ℕ)
    (sbRng sd0 sde : List (List ℕ)) (sx0 sxe lnLvs : List ℕ)
    (G : List T4) (C : List (List T4)) (n : ℕ) : K8V → K8V :=
  Nat.rec (motive := fun _ => K8V → K8V)
    (fun acc => acc)
    (fun iA' ih acc =>
      fN2 (Nat.sub nAs (Nat.succ iA')) fun idx =>
      fL2 (P512G.get [] sbRng idx) fun As =>
      fN2 (lnL As) fun lnA =>
      fL2 (shL 29 U d As) fun sh =>
      fLL2 (tab m fun i => Bool.rec (Bool.rec (bcP 29 sh (P512G.get [] sd0 i)) sh (Nat.beq d 3)) (P512G.get [] sd0 i) (Nat.beq d 0)) fun shSd0 =>
      fL2 (Bool.rec (Bool.rec (bcP 29 sh sx0) sh (Nat.beq d 3)) sx0 (Nat.beq d 0)) fun shSx0 =>
      let Gi := P512G.get [] G idx
      let G0 := P512G.get [] Gi 0
      let G1 := P512G.get [] Gi 1
      let Ci := P512G.get [] C idx
      fLV8 (tab m fun i => xT8V fG2SSR (P512G.get [] G0 i)) fun oG2SSR =>
      fLV8 (tab m fun j => xT8V fG2SRS (P512G.get [] G0 j)) fun oG2SRS =>
      fLLV8 (Bool.rec (oTMatV m fG1SS fGp1R Ci) [] (Nat.ble m 1)) fun oMat =>
      Prod.rec (fun k00 k10 =>
        Prod.rec (fun k01 rest1 => Prod.rec (fun k11 rest2 => Prod.rec (fun k02 k12 =>
          let o3 := xT8V fGc (P512G.get [] G0 0)
          fL2 (Bool.rec (bcP 29 shSx0 sxe) sh (Nat.beq d 3)) fun F3 =>
          let acc' := Bool.rec
            ⟨k00, k01, k02, acc.k03, k10, k11, k12, (o3, F3) :: acc.k13⟩
            ⟨k00, k01, k02, (o3, F3) :: acc.k03, k10, k11, k12, acc.k13⟩
            (Nat.beq (Nat.mod lnA 2) 0)
          ih acc')
          rest2) rest1)
          (kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 m acc.k01 acc.k11 acc.k02 acc.k12))
        (kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat m acc.k00 acc.k10))
    n

def kyU8V (W' U : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : K8V :=
  fL2 (swL W' 0) fun S =>
  fL2 (swL W' e) fun R =>
  fN2 (P512G.get 0 S 0) fun s0 => fN2 (P512G.get 0 S 1) fun s1 => fN2 (P512G.get 0 S 2) fun s2 => fN2 (P512G.get 0 S 3) fun s3 => fN2 (P512G.get 0 S 4) fun s4 =>
  fN2 (P512G.get 0 R 1) fun r1 => fN2 (P512G.get 0 R 2) fun r2 => fN2 (P512G.get 0 R 3) fun r3 => fN2 (P512G.get 0 R 4) fun r4 =>
  fN2 (Bool.rec 0 s0 (Nat.ble 1 d)) fun c1 =>
  fN2 (Bool.rec 0 s1 (Nat.ble 2 d)) fun c2 =>
  fN2 (Bool.rec 0 s2 (Nat.ble 3 d)) fun c3 =>
  fN2 (Bool.rec 0 s1 (Nat.beq d 0)) fun p2S =>
  fN2 (Bool.rec 0 s2 (Nat.ble d 1)) fun p3S =>
  fN2 (Bool.rec 0 s3 (Nat.ble d 2)) fun p4S =>
  fN2 (Bool.rec 0 r1 (Nat.beq d 0)) fun p2R =>
  fN2 (Bool.rec 0 r2 (Nat.ble d 1)) fun p3R =>
  fN2 (Bool.rec 0 r3 (Nat.ble d 2)) fun p4R =>
  let fGc := evalG1 c1 c2 c3 0 0 0 0 0 0 false
  let fG1SS := evalG1 c1 (Nat.add c2 p2S) (Nat.add c3 p3S) p4S s4 0 0 0 0 false
  let fG1SR := evalG1 c1 (Nat.add c2 p2R) (Nat.add c3 p3R) p4R r4 0 0 0 0 false
  let fGp1R := evalG1 0 p2R p3R p4R r4 0 0 0 0 false
  let fG2SSR := evalG1 c1 (Nat.add c2 p2S) (Nat.add c3 p3S) p4S s4 p2R p3R p4R r4 true
  let fG2SRS := evalG1 c1 (Nat.add c2 p2R) (Nat.add c3 p3R) p4R r4 p2S p3S p4S s4 true
  fN2 (Nat.pow 2 (Nat.sub 3 d)) fun m =>
  fN2 (Nat.pow 2 d) fun nAs =>
  fLL2 (sbs (lvs d)) fun sbLvs =>
  fLL2 (sbs (List.range d)) fun sbRng =>
  fLL2 (tab m fun i => sdL 29 U d 0 (P512G.get [] sbLvs i)) fun sd0 =>
  fLL2 (tab m fun j => sdL 29 U d e (P512G.get [] sbLvs j)) fun sde =>
  fL2 (sxL 29 U d 0) fun sx0 =>
  fL2 (sxL 29 U d e) fun sxe =>
  fL2 (tab m fun i => lnL (P512G.get [] sbLvs i)) fun lnLvs =>
  kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C nAs ⟨[], [], [], [], [], [], [], []⟩

def bSum (a b : ℕ) (ps : List (V8 × List ℕ)) : ℕ :=
  (ps.map fun p => p.1.getA a * P512G.get 0 p.2 b).sum

theorem prL_len (n : ℕ) (l : List (List ℕ)) : (prL n l).length = n := by
  cases l with
  | nil => unfold prL onL tab; rw [mp_eq, List.length_map, List.length_range]
  | cons a l =>
    have e : prL n (a :: l) = bcP n a (prL n l) := (fL_eq _ _).trans (fL_eq _ _)
    rw [e]; unfold bcP; rw [fL_eq, fL_eq, cond_ble, fN_eq]
    split_ifs
    · unfold upk tab; rw [mp_eq, List.length_map, List.length_range]
    · unfold bcO tab; rw [mp_eq, List.length_map, List.length_range]

theorem dkL_4 (l : ℕ) (hl : l < 16) : dkL l 4 = [l] := by
  interval_cases l <;> rfl

theorem aL_zero_eq (n : ℕ) (U : List ℕ) {l : ℕ} (hl : l < 16) (h0 : P512G.get 0 U l = 0) :
    aL n U l 4 = onL n := by
  unfold aL sumW
  rw [fN_eq, dkL_4 l hl, an_eq, List.map_singleton, List.sum_singleton, zero_add, h0]
  unfold onL tab; rw [mp_eq, mp_eq]
  refine List.map_congr_left fun i _ => ?_
  cases i <;> rfl

theorem sdL_d3 (U : List ℕ) {l : ℕ} (hl : l < 16) (h0 : P512G.get 0 U l = 0) (K : List ℕ) :
    sdL 29 U 3 l K = onL 29 := by
  unfold sdL
  have hlvs : lvs 3 = [] := rfl
  rw [hlvs]
  have e : prL 29 [aL 29 U l 4] = bcP 29 (aL 29 U l 4) (onL 29) := by
    unfold prL; dsimp only; rw [fL_eq, fL_eq]
  change prL 29 [aL 29 U l 4] = _
  rw [e, aL_zero_eq 29 U hl h0]
  exact bcP_one_right (by norm_num) _ (by unfold onL tab; rw [mp_eq, List.length_map, List.length_range])

theorem sxL_d3 (U : List ℕ) (l : ℕ) : sxL 29 U 3 l = onL 29 := rfl
theorem shL_d0 (U : List ℕ) : shL 29 U 0 [] = onL 29 := rfl

theorem kyGoJV_succ (d lnA ii : ℕ) (lnLvs sh shSd0i : List ℕ) (sde : List (List ℕ))
    (oG2SSR oG2SRS : List V8) (oMat : List (List V8)) (n : ℕ) (k00 k10 : List (V8 × List ℕ)) :
    kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat (n + 1) k00 k10 =
    let sg := (lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs n)) % 2
    let o := if n = 0 then P512G.get V8.zero oG2SSR ii else if ii = 0 then P512G.get V8.zero oG2SRS n else P512G.get V8.zero (P512G.get [] oMat ii) n
    let F := if d = 3 then sh else bcP 29 shSd0i (P512G.get [] sde n)
    if sg = 0 then kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat n ((o, F) :: k00) k10
    else kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat n k00 ((o, F) :: k10) := by
  have h1 : kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat (n + 1) k00 k10 =
      let sg := Nat.mod (Nat.add lnA (Nat.add (P512G.get 0 lnLvs ii) (P512G.get 0 lnLvs n))) 2
      let o := Bool.rec
                 (Bool.rec (P512G.get V8.zero (P512G.get [] oMat ii) n) (P512G.get V8.zero oG2SRS n) (Nat.beq ii 0))
                 (P512G.get V8.zero oG2SSR ii) (Nat.beq n 0)
      fL2 (Bool.rec (bcP 29 shSd0i (P512G.get [] sde n)) sh (Nat.beq d 3)) fun F =>
      Bool.rec (kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat n k00 ((o, F) :: k10))
               (kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat n ((o, F) :: k00) k10)
               (Nat.beq sg 0) := rfl
  rw [h1]; dsimp only
  rw [fL2_eq, bool_rec_beq, bool_rec_beq, bool_rec_beq, bool_rec_beq]
  rfl

theorem kyGoJV_sum (d lnA ii : ℕ) (lnLvs sh shSd0i : List ℕ) (sde : List (List ℕ))
    (oG2SSR oG2SRS : List V8) (oMat : List (List V8)) (n : ℕ) (k00 k10 : List (V8 × List ℕ))
    (a b : ℕ) :
    let res := kyGoJV d lnA ii lnLvs sh shSd0i sde oG2SSR oG2SRS oMat n k00 k10
    (bSum a b res.1 = bSum a b k00 + ((List.range n).map fun j =>
      let sg := (lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs j)) % 2
      let o := if j = 0 then P512G.get V8.zero oG2SSR ii else if ii = 0 then P512G.get V8.zero oG2SRS j else P512G.get V8.zero (P512G.get [] oMat ii) j
      let F := if d = 3 then sh else bcP 29 shSd0i (P512G.get [] sde j)
      if sg = 0 then o.getA a * P512G.get 0 F b else 0).sum) ∧
    (bSum a b res.2 = bSum a b k10 + ((List.range n).map fun j =>
      let sg := (lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs j)) % 2
      let o := if j = 0 then P512G.get V8.zero oG2SSR ii else if ii = 0 then P512G.get V8.zero oG2SRS j else P512G.get V8.zero (P512G.get [] oMat ii) j
      let F := if d = 3 then sh else bcP 29 shSd0i (P512G.get [] sde j)
      if sg = 1 then o.getA a * P512G.get 0 F b else 0).sum) := by
  induction n generalizing k00 k10 with
  | zero => dsimp only [kyGoJV]; simp
  | succ n ih =>
    dsimp only; rw [kyGoJV_succ]; dsimp only
    by_cases hsg : (lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs n)) % 2 = 0
    · have hsg_ne1 : ¬((lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs n)) % 2 = 1) := by omega
      rw [if_pos hsg]
      obtain ⟨h1, h2⟩ := ih _ k10
      dsimp only at h1 h2
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg, h1]
        simp only [bSum, List.map_cons, List.sum_cons]; ring
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg_ne1, h2, add_zero]
    · have hsg1 : (lnA + (P512G.get 0 lnLvs ii + P512G.get 0 lnLvs n)) % 2 = 1 := by omega
      rw [if_neg hsg]
      obtain ⟨h1, h2⟩ := ih k00 _
      dsimp only at h1 h2
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg, h1, add_zero]
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg1, h2]
        simp only [bSum, List.map_cons, List.sum_cons]; ring

theorem kyGoIV_sum (d m lnA : ℕ) (lnLvs sh : List ℕ) (shSd0 sde : List (List ℕ))
    (oG2SSR oG2SRS : List V8) (oMat : List (List V8)) (n : ℕ) (k00 k10 : List (V8 × List ℕ))
    (a b : ℕ) :
    let res := kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat n k00 k10
    (bSum a b res.1 = bSum a b k00 + ((List.range n).flatMap fun i => (List.range m).map fun j =>
      let sg := (lnA + (P512G.get 0 lnLvs i + P512G.get 0 lnLvs j)) % 2
      let o := if j = 0 then P512G.get V8.zero oG2SSR i else if i = 0 then P512G.get V8.zero oG2SRS j else P512G.get V8.zero (P512G.get [] oMat i) j
      let F := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) (P512G.get [] sde j)
      if sg = 0 then o.getA a * P512G.get 0 F b else 0).sum) ∧
    (bSum a b res.2 = bSum a b k10 + ((List.range n).flatMap fun i => (List.range m).map fun j =>
      let sg := (lnA + (P512G.get 0 lnLvs i + P512G.get 0 lnLvs j)) % 2
      let o := if j = 0 then P512G.get V8.zero oG2SSR i else if i = 0 then P512G.get V8.zero oG2SRS j else P512G.get V8.zero (P512G.get [] oMat i) j
      let F := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) (P512G.get [] sde j)
      if sg = 1 then o.getA a * P512G.get 0 F b else 0).sum) := by
  induction n generalizing k00 k10 with
  | zero => dsimp only [kyGoIV]; simp
  | succ n ih =>
    have hstep : kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat (n + 1) k00 k10 =
        let p := kyGoJV d lnA n lnLvs sh (P512G.get [] shSd0 n) sde oG2SSR oG2SRS oMat m k00 k10
        kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat n p.1 p.2 := rfl
    dsimp only; rw [hstep]; dsimp only
    have hj := kyGoJV_sum d lnA n lnLvs sh (P512G.get [] shSd0 n) sde oG2SSR oG2SRS oMat m k00 k10 a b
    dsimp only at hj
    have hi := ih (kyGoJV d lnA n lnLvs sh (P512G.get [] shSd0 n) sde oG2SSR oG2SRS oMat m k00 k10).1
                  (kyGoJV d lnA n lnLvs sh (P512G.get [] shSd0 n) sde oG2SSR oG2SRS oMat m k00 k10).2
    dsimp only at hi
    constructor
    · rw [List.range_succ, List.flatMap_append, List.sum_append, List.flatMap_singleton, hi.1, hj.1]; ring
    · rw [List.range_succ, List.flatMap_append, List.sum_append, List.flatMap_singleton, hi.2, hj.2]; ring

theorem kyGoC12V_succ (d lnA : ℕ) (fG1SS fG1SR : List ℕ → ℕ) (lnLvs sh shSx0 sxe : List ℕ)
    (shSd0 sde : List (List ℕ)) (G1 : List (List (List ℕ))) (n : ℕ)
    (k01 k11 k02 k12 : List (V8 × List ℕ)) :
    kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 (n + 1) k01 k11 k02 k12 =
    let sg := (lnA + P512G.get 0 lnLvs n + 1) % 2
    let o1 := xT8V fG1SS (P512G.get [] G1 n)
    let F1 := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 n) sxe
    let o2 := xT8V fG1SR (P512G.get [] G1 n)
    let F2 := if d = 3 then sh else bcP 29 shSx0 (P512G.get [] sde n)
    if sg = 0 then kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 n ((o1, F1) :: k01) k11 ((o2, F2) :: k02) k12
    else kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 n k01 ((o1, F1) :: k11) k02 ((o2, F2) :: k12) := by
  have h1 : kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 (n + 1) k01 k11 k02 k12 =
      let sg := Nat.mod (Nat.succ (Nat.add lnA (P512G.get 0 lnLvs n))) 2
      let o1 := xT8V fG1SS (P512G.get [] G1 n)
      fL2 (Bool.rec (bcP 29 (P512G.get [] shSd0 n) sxe) sh (Nat.beq d 3)) fun F1 =>
      let o2 := xT8V fG1SR (P512G.get [] G1 n)
      fL2 (Bool.rec (bcP 29 shSx0 (P512G.get [] sde n)) sh (Nat.beq d 3)) fun F2 =>
      Bool.rec
        (kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 n k01 ((o1, F1) :: k11) k02 ((o2, F2) :: k12))
        (kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 n ((o1, F1) :: k01) k11 ((o2, F2) :: k02) k12)
        (Nat.beq sg 0) := rfl
  rw [h1]; dsimp only
  rw [fL2_eq, fL2_eq, bool_rec_beq, bool_rec_beq, bool_rec_beq]
  rfl

theorem kyGoC12V_sum (d lnA : ℕ) (fG1SS fG1SR : List ℕ → ℕ) (lnLvs sh shSx0 sxe : List ℕ)
    (shSd0 sde : List (List ℕ)) (G1 : List (List (List ℕ))) (n : ℕ)
    (k01 k11 k02 k12 : List (V8 × List ℕ)) (a b : ℕ) :
    let res := kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 n k01 k11 k02 k12
    (bSum a b res.1 = bSum a b k01 + ((List.range n).map fun i =>
      let sg := (lnA + P512G.get 0 lnLvs i + 1) % 2
      let F1 := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) sxe
      if sg = 0 then (xT8V fG1SS (P512G.get [] G1 i)).getA a * P512G.get 0 F1 b else 0).sum) ∧
    (bSum a b res.2.1 = bSum a b k11 + ((List.range n).map fun i =>
      let sg := (lnA + P512G.get 0 lnLvs i + 1) % 2
      let F1 := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) sxe
      if sg = 1 then (xT8V fG1SS (P512G.get [] G1 i)).getA a * P512G.get 0 F1 b else 0).sum) ∧
    (bSum a b res.2.2.1 = bSum a b k02 + ((List.range n).map fun i =>
      let sg := (lnA + P512G.get 0 lnLvs i + 1) % 2
      let F2 := if d = 3 then sh else bcP 29 shSx0 (P512G.get [] sde i)
      if sg = 0 then (xT8V fG1SR (P512G.get [] G1 i)).getA a * P512G.get 0 F2 b else 0).sum) ∧
    (bSum a b res.2.2.2 = bSum a b k12 + ((List.range n).map fun i =>
      let sg := (lnA + P512G.get 0 lnLvs i + 1) % 2
      let F2 := if d = 3 then sh else bcP 29 shSx0 (P512G.get [] sde i)
      if sg = 1 then (xT8V fG1SR (P512G.get [] G1 i)).getA a * P512G.get 0 F2 b else 0).sum) := by
  induction n generalizing k01 k11 k02 k12 with
  | zero => dsimp only [kyGoC12V]; simp
  | succ n ih =>
    dsimp only; rw [kyGoC12V_succ]; dsimp only
    by_cases hsg : (lnA + P512G.get 0 lnLvs n + 1) % 2 = 0
    · have hsg_ne1 : ¬((lnA + P512G.get 0 lnLvs n + 1) % 2 = 1) := by omega
      rw [if_pos hsg]
      obtain ⟨h1, h2, h3, h4⟩ := ih _ k11 _ k12
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg, h1]
        simp only [bSum, List.map_cons, List.sum_cons]; ring
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg_ne1, h2, add_zero]
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg, h3]
        simp only [bSum, List.map_cons, List.sum_cons]; ring
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg_ne1, h4, add_zero]
    · have hsg1 : (lnA + P512G.get 0 lnLvs n + 1) % 2 = 1 := by omega
      rw [if_neg hsg]
      obtain ⟨h1, h2, h3, h4⟩ := ih k01 _ k02 _
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg, h1, add_zero]
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg1, h2]
        simp only [bSum, List.map_cons, List.sum_cons]; ring
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg hsg, h3, add_zero]
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos hsg1, h4]
        simp only [bSum, List.map_cons, List.sum_cons]; ring

def nx2 (m : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun x xs ih => List.rec (motive := fun _ => List ℕ) [] (fun y _ _ => fN2 (Nat.add y (Nat.mul m x)) fun v => v :: ih) xs) l

theorem nx2_eq (m : ℕ) (l : List ℕ) : nx2 m l = nx m l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change fN2 (Nat.add y (Nat.mul m x)) (fun v => v :: nx2 m (y :: ys)) = _
      rw [fN2_eq, ih]; rfl

def itr2 (m n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) (0 :: ih []) (fun h _ _ => h :: ih (nx2 m l)) l) n

theorem itr2_eq (m n : ℕ) (l : List ℕ) : itr2 m n l = itr m n l := by
  have gen : ∀ (R : List ℕ) (l : List ℕ),
      itr2 m R.length l =
      (List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
        (fun _ _ ih l => P512G.get 0 l 0 :: fL (nx m l) ih) R : List ℕ → List ℕ) l := fun R => by
    induction R with
    | nil => intro _; rfl
    | cons _ R ih =>
      intro l
      change (List.rec (motive := fun _ => List ℕ) (0 :: itr2 m R.length []) (fun h _ _ => h :: itr2 m R.length (nx2 m l)) l) =
        P512G.get 0 l 0 :: fL (nx m l) _
      rw [fL_eq, ← ih]
      cases l <;> simp [P512G.get, nx2_eq, nx]
  unfold itr; simpa using gen (List.range n) l

def zA2 (o n : ℕ) : List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih F acc =>
      List.rec (motive := fun _ => List ℕ)
        (List.rec (motive := fun _ => List ℕ) (0 :: ih [] []) (fun a at_ _ => a :: ih [] at_) acc)
        (fun f ft _ =>
          List.rec (motive := fun _ => List ℕ)
            (fN2 (Nat.mul o f) fun v => v :: ih ft [])
            (fun a at_ _ => fN2 (Nat.add a (Nat.mul o f)) fun v => v :: ih ft at_) acc)
        F) n

theorem zA2_len (o n : ℕ) (F acc : List ℕ) : (zA2 o n F acc).length = n := by
  induction n generalizing F acc with
  | zero => rfl
  | succ n ih =>
    cases F with
    | nil => cases acc <;> [exact congrArg Nat.succ (ih [] []); exact congrArg Nat.succ (ih [] _)]
    | cons f ft =>
      cases acc with
      | nil => change (fN2 _ fun v => v :: zA2 o n ft []).length = _; rw [fN2_eq, List.length_cons, ih]
      | cons a at_ => change (fN2 _ fun v => v :: zA2 o n ft at_).length = _; rw [fN2_eq, List.length_cons, ih]

theorem zA2_get (o n : ℕ) (F acc : List ℕ) {i : ℕ} (hi : i < n) :
    P512G.get 0 (zA2 o n F acc) i = P512G.get 0 acc i + o * P512G.get 0 F i := by
  induction n generalizing F acc i with
  | zero => omega
  | succ n ih =>
    cases F with
    | nil =>
      cases acc with
      | nil => cases i <;> [simp [zA2, P512G.get]; exact (ih [] [] (by omega)).trans (by simp [P512G.get])]
      | cons a at_ => cases i <;> [simp [zA2, P512G.get]; exact (ih [] at_ (by omega)).trans (by simp [P512G.get])]
    | cons f ft =>
      cases acc with
      | nil =>
        cases i with
        | zero => dsimp only [zA2]; rw [fN2_eq]; simp [P512G.get, Nat.mul_eq]
        | succ i =>
          change P512G.get 0 (fN2 (Nat.mul o f) fun v => v :: zA2 o n ft []) (i + 1) = _
          rw [fN2_eq]; exact (ih ft [] (by omega)).trans (by simp [P512G.get])
      | cons a at_ =>
        cases i with
        | zero => dsimp only [zA2]; rw [fN2_eq]; simp [P512G.get, Nat.add_eq, Nat.mul_eq]
        | succ i =>
          change P512G.get 0 (fN2 (Nat.add a (Nat.mul o f)) fun v => v :: zA2 o n ft at_) (i + 1) = _
          rw [fN2_eq]; exact (ih ft at_ (by omega)).trans (by simp [P512G.get])

def addL2 (n : ℕ) : List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih xs ys =>
      List.rec (motive := fun _ => List ℕ)
        (List.rec (motive := fun _ => List ℕ) (0 :: ih [] []) (fun y yt _ => y :: ih [] yt) ys)
        (fun x xt _ =>
          List.rec (motive := fun _ => List ℕ)
            (x :: ih xt [])
            (fun y yt _ => fN2 (Nat.add x y) fun v => v :: ih xt yt) ys)
        xs) n

theorem addL2_get (n : ℕ) (xs ys : List ℕ) {i : ℕ} (hi : i < n) :
    P512G.get 0 (addL2 n xs ys) i = P512G.get 0 xs i + P512G.get 0 ys i := by
  induction n generalizing xs ys i with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => cases i <;> [rfl; exact (ih [] [] (by omega)).trans (by simp [P512G.get])]
      | cons y yt => cases i <;> [simp [addL2, P512G.get]; exact ih [] yt (by omega)]
    | cons x xt =>
      cases ys with
      | nil => cases i <;> [simp [addL2, P512G.get]; exact ih xt [] (by omega)]
      | cons y yt =>
        cases i with
        | zero => dsimp only [addL2]; rw [fN2_eq]; rfl
        | succ i =>
          change P512G.get 0 (fN2 (Nat.add x y) fun v => v :: addL2 n xt yt) (i + 1) = _
          rw [fN2_eq]; exact ih xt yt (by omega)

def subL2 (n : ℕ) : List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih xs ys =>
      List.rec (motive := fun _ => List ℕ)
        (0 :: ih [] (List.tail ys))
        (fun x xt _ =>
          List.rec (motive := fun _ => List ℕ)
            (x :: ih xt [])
            (fun y yt _ => fN2 (Nat.sub x y) fun v => v :: ih xt yt) ys)
        xs) n

theorem subL2_get (n : ℕ) (xs ys : List ℕ) {i : ℕ} (hi : i < n) :
    P512G.get 0 (subL2 n xs ys) i = P512G.get 0 xs i - P512G.get 0 ys i := by
  induction n generalizing xs ys i with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil =>
      cases i with
      | zero => simp [subL2, P512G.get]
      | succ i => exact (ih [] ys.tail (by omega)).trans (by simp [P512G.get])
    | cons x xt =>
      cases ys with
      | nil => cases i <;> [simp [subL2, P512G.get]; exact (ih xt [] (by omega)).trans (by simp [P512G.get])]
      | cons y yt =>
        cases i with
        | zero => dsimp only [subL2]; rw [fN2_eq]; rfl
        | succ i =>
          change P512G.get 0 (fN2 (Nat.sub x y) fun v => v :: subL2 n xt yt) (i + 1) = _
          rw [fN2_eq]; exact ih xt yt (by omega)

def subSalt2 (t0 t2 n : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → List ℕ) (fun _ _ _ => [])
    (fun _ ih tot p0 p2 =>
      List.rec (motive := fun _ => List ℕ) (0 :: ih [] (List.tail p0) (List.tail p2))
        (fun x xt _ =>
          List.rec (motive := fun _ => List ℕ) (x :: ih xt [] (List.tail p2))
            (fun a at_ _ =>
              List.rec (motive := fun _ => List ℕ) (Nat.sub x (Nat.mul t0 a) :: ih xt at_ [])
                (fun b bt _ => fN2 (Nat.sub x (Nat.add (Nat.mul t0 a) (Nat.mul t2 b))) fun v => v :: ih xt at_ bt) p2) p0) tot) n

theorem subSalt2_get (t0 t2 n : ℕ) (tot p0 p2 : List ℕ)
    (hp0 : n ≤ p0.length) (hp2 : n ≤ p2.length) {i : ℕ} (hi : i < n) :
    P512G.get 0 (subSalt2 t0 t2 n tot p0 p2) i = P512G.get 0 tot i - (t0 * P512G.get 0 p0 i + t2 * P512G.get 0 p2 i) := by
  induction n generalizing tot p0 p2 i with
  | zero => omega
  | succ n ih =>
    cases p0 with
    | nil => simp at hp0
    | cons a at_ =>
      cases p2 with
      | nil => simp at hp2
      | cons b bt =>
        cases tot with
        | nil =>
          cases i with
          | zero => simp [subSalt2, P512G.get]
          | succ i => exact (ih [] at_ bt (by simpa using hp0) (by simpa using hp2) (by omega)).trans (by simp [P512G.get])
        | cons x xt =>
          cases i with
          | zero => dsimp only [subSalt2]; rw [fN2_eq]; rfl
          | succ i =>
            change P512G.get 0 (fN2 _ fun v => v :: subSalt2 t0 t2 n xt at_ bt) (i + 1) = _
            rw [fN2_eq]; exact ih xt at_ bt (by simpa using hp0) (by simpa using hp2) (by omega)

def mkSalt2 (n t : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih p => fN2 p fun p => p :: ih (Nat.mul p 3)) n t

theorem mkSalt2_len (n t : ℕ) : (mkSalt2 n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => change (fN2 t fun p => p :: mkSalt2 n (Nat.mul p 3)).length = _; rw [fN2_eq, List.length_cons, ih]

theorem mkSalt2_get (n t : ℕ) {i : ℕ} (hi : i < n) :
    P512G.get 0 (mkSalt2 n t) i = t * 3 ^ i := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => change P512G.get 0 (fN2 t fun p => p :: mkSalt2 n (Nat.mul p 3)) 0 = _; rw [fN2_eq]; simp [P512G.get]
    | succ i =>
      change P512G.get 0 (fN2 t fun p => p :: mkSalt2 n (Nat.mul p 3)) (i + 1) = _
      rw [fN2_eq]; exact (ih (t * 3) (by omega)).trans (by ring)

def powList2 (base n cur : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih c => fN2 c fun c => c :: ih (Nat.mul c base)) n cur

theorem powList2_len (base n cur : ℕ) : (powList2 base n cur).length = n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => change (fN2 cur fun c => c :: powList2 base n (Nat.mul c base)).length = _; rw [fN2_eq, List.length_cons, ih]

theorem powList2_get (base n cur : ℕ) {i : ℕ} (hi : i < n) :
    P512G.get 0 (powList2 base n cur) i = cur * base ^ i := by
  induction n generalizing cur i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => change P512G.get 0 (fN2 cur fun c => c :: powList2 base n (Nat.mul c base)) 0 = _; rw [fN2_eq]; simp [P512G.get]
    | succ i =>
      change P512G.get 0 (fN2 cur fun c => c :: powList2 base n (Nat.mul c base)) (i + 1) = _
      rw [fN2_eq]; exact (ih (cur * base) (by omega)).trans (by ring)

def hABucketV (n a : ℕ) (ps : List (V8 × List ℕ)) (init : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun p _ ih acc => Prod.rec (fun o F =>
      fN2 (o.getA a) fun oa => Bool.rec (ih (zA2 oa n F acc)) (ih acc) (Nat.beq oa 0)) p) ps init

theorem hABucketV_len (n a : ℕ) (ps : List (V8 × List ℕ)) (init : List ℕ) (hl : init.length = n) :
    (hABucketV n a ps init).length = n := by
  induction ps generalizing init with
  | nil => exact hl
  | cons p ps ih =>
    rcases p with ⟨o, F⟩
    change (fN2 (o.getA a) fun oa => Bool.rec (motive := fun _ => List ℕ) (hABucketV n a ps (zA2 oa n F init)) (hABucketV n a ps init) (Nat.beq oa 0)).length = n
    rw [fN2_eq, bool_rec_eq]; split_ifs
    · exact ih init hl
    · exact ih _ (zA2_len _ _ _ _)

theorem hABucketV_get (n a : ℕ) (ps : List (V8 × List ℕ)) (init : List ℕ) {b : ℕ} (hb : b < n) :
    P512G.get 0 (hABucketV n a ps init) b = P512G.get 0 init b + bSum a b ps := by
  induction ps generalizing init with
  | nil => simp [hABucketV, bSum]
  | cons p ps ih =>
    rcases p with ⟨o, F⟩
    change P512G.get 0 (fN2 (o.getA a) fun oa => Bool.rec (hABucketV n a ps (zA2 oa n F init)) (hABucketV n a ps init) (Nat.beq oa 0)) b = _
    rw [fN2_eq, bool_rec_eq, bSum, List.map_cons, List.sum_cons]
    split_ifs with h0
    · rw [ih, Nat.eq_of_beq_eq_true h0]; simp [bSum]
    · rw [ih, zA2_get _ _ _ _ hb]; simp only [bSum]; omega

theorem itr_len (m n : ℕ) (l : List ℕ) : (itr m n l).length = n := by
  have gen : ∀ (R : List ℕ) (l : List ℕ),
      ((List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
        (fun _ _ ih l => P512G.get 0 l 0 :: fL (nx m l) ih) R : List ℕ → List ℕ) l).length = R.length := fun R => by
    induction R with
    | nil => intro _; rfl
    | cons _ R ih => intro l; change (P512G.get 0 l 0 :: fL (nx m l) _).length = _; rw [fL_eq, List.length_cons, ih, List.length_cons]
  unfold itr; simpa using gen (List.range n) l

theorem itr_comp (R B n : ℕ) (l : List ℕ) (hl : n ≤ l.length) {b : ℕ} (hb : b < n) :
    P512G.get 0 (itr R n (itr B n l)) b = P512G.get 0 (itr (R + B) n l) b := by
  rw [itr_get R n _ (by rw [itr_len]) b hb, itr_get (R + B) n l hl b hb]
  have step1 : ∀ k ∈ range (b + 1),
      b.choose k * (P512G.get 0 (itr B n l) k * R ^ (b - k)) =
      ∑ j ∈ range (k + 1), b.choose k * k.choose j * P512G.get 0 l j * B ^ (k - j) * R ^ (b - k) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [itr_get B n l hl k (by omega), sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl step1]
  have swap : ∑ k ∈ range (b + 1), ∑ j ∈ range (k + 1), b.choose k * k.choose j * P512G.get 0 l j * B ^ (k - j) * R ^ (b - k) =
      ∑ j ∈ range (b + 1), ∑ k ∈ Ico j (b + 1), b.choose k * k.choose j * P512G.get 0 l j * B ^ (k - j) * R ^ (b - k) := by
    simp only [sum_sigma']
    refine sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢; omega
    · intro p hp; simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢; omega
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [swap]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have shift : ∑ k ∈ Ico j (b + 1), b.choose k * k.choose j * P512G.get 0 l j * B ^ (k - j) * R ^ (b - k) =
      ∑ i ∈ range (b - j + 1), b.choose (j + i) * (j + i).choose j * P512G.get 0 l j * B ^ i * R ^ (b - j - i) := by
    refine sum_nbij' (fun k => k - j) (fun i => j + i) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
    · intro k hk; simp only [mem_Ico] at hk; omega
    · intro i _; omega
    · intro k hk; simp only [mem_Ico] at hk
      rw [show j + (k - j) = k by omega, show b - j - (k - j) = b - k by omega]
  rw [shift]
  have binom : ∑ i ∈ range (b - j + 1), b.choose (j + i) * (j + i).choose j * P512G.get 0 l j * B ^ i * R ^ (b - j - i) =
      b.choose j * (P512G.get 0 l j * ∑ i ∈ range (b - j + 1), (b - j).choose i * B ^ i * R ^ (b - j - i)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hch : b.choose (j + i) * (j + i).choose j = b.choose j * (b - j).choose i := by
      have h1 := Nat.choose_mul (k := j + i) (s := j) (n := b) (by omega)
      rw [show j + i - j = i by omega] at h1; exact h1
    calc b.choose (j + i) * (j + i).choose j * P512G.get 0 l j * B ^ i * R ^ (b - j - i)
        = (b.choose (j + i) * (j + i).choose j) * P512G.get 0 l j * B ^ i * R ^ (b - j - i) := by ring
      _ = (b.choose j * (b - j).choose i) * P512G.get 0 l j * B ^ i * R ^ (b - j - i) := by rw [hch]
      _ = _ := by ring
  rw [binom, add_comm R B, add_pow B R (b - j)]
  congr 2; refine sum_congr rfl fun i _ => by simp only [Nat.cast_id]; ring

def rwSFV (n a : ℕ) (t0 t2 R B : ℕ) (pRB3 pB3 : List ℕ)
    (k0 k1 k2 k3 : List (V8 × List ℕ)) : List ℕ :=
  let h0 := hABucketV n a k0 (mkSalt2 n t0)
  let g0 := itr2 B n h0
  let h01 := hABucketV n a k1 g0
  let g01 := itr2 R n h01
  let h2 := hABucketV n a k2 (mkSalt2 n t2)
  let g2 := itr2 B n h2
  let tot := hABucketV n a k3 (addL2 n g2 g01)
  subSalt2 t0 t2 n tot pRB3 pB3

theorem rwSFV_get (n a t0 t2 R B : ℕ) (pRB3 pB3 : List ℕ)
    (hpRB3 : ∀ b < n, P512G.get 0 pRB3 b = (R + B + 3) ^ b) (hlRB3 : n ≤ pRB3.length)
    (hpB3 : ∀ b < n, P512G.get 0 pB3 b = (B + 3) ^ b) (hlB3 : n ≤ pB3.length)
    (k0 k1 k2 k3 : List (V8 × List ℕ)) {b : ℕ} (hb : b < n) :
    P512G.get 0 (rwSFV n a t0 t2 R B pRB3 pB3 k0 k1 k2 k3) b =
    (∑ k ∈ range (b + 1), b.choose k * (bSum a k k0 * (R + B) ^ (b - k))) +
    (∑ k ∈ range (b + 1), b.choose k * (bSum a k k1 * R ^ (b - k))) +
    (∑ k ∈ range (b + 1), b.choose k * (bSum a k k2 * B ^ (b - k))) +
    bSum a b k3 := by
  unfold rwSFV
  have hl_h0 : (hABucketV n a k0 (mkSalt2 n t0)).length = n := hABucketV_len _ _ _ _ (mkSalt2_len _ _)
  have hl_g0 : (itr2 B n (hABucketV n a k0 (mkSalt2 n t0))).length = n := by rw [itr2_eq, itr_len]
  have hl_h01 : (hABucketV n a k1 (itr2 B n (hABucketV n a k0 (mkSalt2 n t0)))).length = n := hABucketV_len _ _ _ _ hl_g0
  have hl_h2 : (hABucketV n a k2 (mkSalt2 n t2)).length = n := hABucketV_len _ _ _ _ (mkSalt2_len _ _)
  rw [subSalt2_get t0 t2 n _ pRB3 pB3 hlRB3 hlB3 hb, hpRB3 b hb, hpB3 b hb]
  rw [hABucketV_get _ _ _ _ hb, addL2_get _ _ _ hb]
  rw [itr2_eq R n, itr_get R n _ (by omega) b hb]
  have hg01 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hABucketV n a k1 (itr2 B n (hABucketV n a k0 (mkSalt2 n t0)))) k * R ^ (b - k)) =
      P512G.get 0 (itr R n (itr B n (hABucketV n a k0 (mkSalt2 n t0)))) b +
      ∑ k ∈ range (b + 1), b.choose k * (bSum a k k1 * R ^ (b - k)) := by
    rw [itr_get R n _ (by rw [itr_len]) b hb, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [hABucketV_get _ _ _ _ (by omega), itr2_eq]; ring
  rw [hg01, itr_comp R B n _ (by omega) hb, itr_get (R + B) n _ (by omega) b hb]
  have hh0 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hABucketV n a k0 (mkSalt2 n t0)) k * (R + B) ^ (b - k)) =
      t0 * (R + B + 3) ^ b + ∑ k ∈ range (b + 1), b.choose k * (bSum a k k0 * (R + B) ^ (b - k)) := by
    have hpow : t0 * (R + B + 3) ^ b = ∑ k ∈ range (b + 1), b.choose k * (t0 * 3 ^ k * (R + B) ^ (b - k)) := by
      rw [add_comm (R + B) 3, add_pow 3 (R + B) b, mul_sum]
      refine sum_congr rfl fun k _ => by simp only [Nat.cast_id]; ring
    rw [hpow, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [hABucketV_get _ _ _ _ (by omega), mkSalt2_get _ _ (by omega)]; ring
  rw [itr2_eq B n, itr_get B n _ (by omega) b hb]
  have hh2 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hABucketV n a k2 (mkSalt2 n t2)) k * B ^ (b - k)) =
      t2 * (B + 3) ^ b + ∑ k ∈ range (b + 1), b.choose k * (bSum a k k2 * B ^ (b - k)) := by
    have hpow : t2 * (B + 3) ^ b = ∑ k ∈ range (b + 1), b.choose k * (t2 * 3 ^ k * B ^ (b - k)) := by
      rw [add_comm B 3, add_pow 3 B b, mul_sum]
      refine sum_congr rfl fun k _ => by simp only [Nat.cast_id]; ring
    rw [hpow, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [hABucketV_get _ _ _ _ (by omega), mkSalt2_get _ _ (by omega)]; ring
  rw [hh0, hh2]
  omega

def rowTFV (n a R B : ℕ) (pRB3 pB3 : List ℕ) (K : K8V) : List ℕ :=
  fN2 (Nat.add (Nat.mul 16 a) 1) fun t =>
  subL2 n (rwSFV n a t (Nat.add t 2) R B pRB3 pB3 K.k00 K.k01 K.k02 K.k03)
          (rwSFV n a (Nat.add t 4) (Nat.add t 6) R B pRB3 pB3 K.k10 K.k11 K.k12 K.k13)

structure CkCtx where
  B1 : ℕ
  B2 : ℕ
  B4 : ℕ
  B8 : ℕ
  B16 : ℕ
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  m16 : ℕ
  R1 : ℕ
  R2 : ℕ
  R4 : ℕ
  R8 : ℕ
  R16 : ℕ
  e1 : ℕ
  e2 : ℕ
  e4 : ℕ
  e8 : ℕ
  e16 : ℕ

def slotOkFast (dExp qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Nat.ble n (Nat.shiftRight e (Nat.sub qExp dExp)))
    (fN2 (Nat.sub dExp qExp) fun sh =>
     fN2 (Nat.shiftRight n sh) fun q =>
     Bool.rec (motive := fun _ => Bool)
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.shiftLeft e sh) n) (Nat.beq q e))
       true
       (Nat.ble (Nat.succ q) e))
    (Nat.ble qExp dExp)

theorem slotOkFast_ok {dExp qExp n e : ℕ} (h : slotOkFast dExp qExp n e = true) :
    n * 2 ^ qExp ≤ e * 2 ^ dExp := by
  unfold slotOkFast at h
  rw [bool_rec_eq] at h
  split_ifs at h with hle
  · have hqd : qExp ≤ dExp := Nat.le_of_ble_eq_true hle
    rw [fN2_eq, fN2_eq, bool_rec_eq, bool_rec_eq] at h
    have hpow : 2 ^ dExp = 2 ^ (dExp - qExp) * 2 ^ qExp := by rw [← pow_add, Nat.sub_add_cancel hqd]
    rw [hpow, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    have hdiv := Nat.div_add_mod n (2 ^ (dExp - qExp))
    rw [mul_comm] at hdiv
    have hmod : n % 2 ^ (dExp - qExp) < 2 ^ (dExp - qExp) := Nat.mod_lt n (by positivity)
    split_ifs at h with h1 h2
    · have hlt : n / 2 ^ (dExp - qExp) + 1 ≤ e := by
        simpa [show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow] using Nat.le_of_ble_eq_true h1
      have : (n / 2 ^ (dExp - qExp) + 1) * 2 ^ (dExp - qExp) ≤ e * 2 ^ (dExp - qExp) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      omega
    · have heq : e * 2 ^ (dExp - qExp) = n := by
        simpa [show ∀ a b, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl, Nat.shiftLeft_eq] using Nat.eq_of_beq_eq_true h
      omega
  · have hlt : dExp < qExp := by
      have := mt Nat.ble_eq.mpr hle; omega
    have hle' : n ≤ e / 2 ^ (qExp - dExp) := by
      simpa [show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow] using Nat.le_of_ble_eq_true h
    have hpow : 2 ^ qExp = 2 ^ (qExp - dExp) * 2 ^ dExp := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc n * 2 ^ (qExp - dExp) ≤ (e / 2 ^ (qExp - dExp)) * 2 ^ (qExp - dExp) := Nat.mul_le_mul_right _ hle'
      _ ≤ e := Nat.div_mul_le_self e _

def dc1_0 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (slotOkFast dExp qExp n (Nat.land e c.m1)) true (Nat.beq len 0)
def dc1_1 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div n c.B1) fun hi => fN2 (Nat.sub n (Nat.mul hi c.B1)) fun lo =>
     fN2 (Nat.land e c.m1) fun eLo => fN2 (Nat.shiftRight e 64) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (slotOkFast dExp (Nat.add qExp 10) hi (Nat.land eHi c.m1)) (slotOkFast dExp qExp lo eLo))
    (dc1_0 c dExp len qExp n e) (Nat.ble len 1)
def dc1_2 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div n c.B2) fun hi => fN2 (Nat.sub n (Nat.mul hi c.B2)) fun lo =>
     fN2 (Nat.land e c.m2) fun eLo => fN2 (Nat.shiftRight e 128) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc1_1 c dExp (Nat.sub len 2) (Nat.add qExp 20) hi eHi) (dc1_1 c dExp 2 qExp lo eLo))
    (dc1_1 c dExp len qExp n e) (Nat.ble len 2)
def dc1_3 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div n c.B4) fun hi => fN2 (Nat.sub n (Nat.mul hi c.B4)) fun lo =>
     fN2 (Nat.land e c.m4) fun eLo => fN2 (Nat.shiftRight e 256) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc1_2 c dExp (Nat.sub len 4) (Nat.add qExp 40) hi eHi) (dc1_2 c dExp 4 qExp lo eLo))
    (dc1_2 c dExp len qExp n e) (Nat.ble len 4)
def dc1_4 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div n c.B8) fun hi => fN2 (Nat.sub n (Nat.mul hi c.B8)) fun lo =>
     fN2 (Nat.land e c.m8) fun eLo => fN2 (Nat.shiftRight e 512) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc1_3 c dExp (Nat.sub len 8) (Nat.add qExp 80) hi eHi) (dc1_3 c dExp 8 qExp lo eLo))
    (dc1_3 c dExp len qExp n e) (Nat.ble len 8)
def dc1_5 (c : CkCtx) (dExp len qExp n e : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div n c.B16) fun hi => fN2 (Nat.sub n (Nat.mul hi c.B16)) fun lo =>
     fN2 (Nat.land e c.m16) fun eLo => fN2 (Nat.shiftRight e 1024) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc1_4 c dExp (Nat.sub len 16) (Nat.add qExp 160) hi eHi) (dc1_4 c dExp 16 qExp lo eLo))
    (dc1_4 c dExp len qExp n e) (Nat.ble len 16)

def dc2_0 (c : CkCtx) (dExp s len x0 N E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (dc1_5 c dExp (Nat.sub (Nat.succ s) x0) (Nat.add 40 (Nat.mul 10 x0)) N (Nat.land E c.e1))
    true (Nat.beq len 0)
def dc2_1 (c : CkCtx) (dExp s len x0 N E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div N c.R1) fun hi => fN2 (Nat.sub N (Nat.mul hi c.R1)) fun lo =>
     fN2 (Nat.land E c.e1) fun eLo => fN2 (Nat.shiftRight E 1856) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc2_0 c dExp s 1 (Nat.succ x0) hi eHi)
       (dc1_5 c dExp (Nat.sub (Nat.succ s) x0) (Nat.add 40 (Nat.mul 10 x0)) lo eLo))
    (dc2_0 c dExp s len x0 N E) (Nat.ble len 1)
def dc2_2 (c : CkCtx) (dExp s len x0 N E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div N c.R2) fun hi => fN2 (Nat.sub N (Nat.mul hi c.R2)) fun lo =>
     fN2 (Nat.land E c.e2) fun eLo => fN2 (Nat.shiftRight E 3712) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc2_1 c dExp s (Nat.sub len 2) (Nat.add x0 2) hi eHi) (dc2_1 c dExp s 2 x0 lo eLo))
    (dc2_1 c dExp s len x0 N E) (Nat.ble len 2)
def dc2_3 (c : CkCtx) (dExp s len x0 N E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div N c.R4) fun hi => fN2 (Nat.sub N (Nat.mul hi c.R4)) fun lo =>
     fN2 (Nat.land E c.e4) fun eLo => fN2 (Nat.shiftRight E 7424) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc2_2 c dExp s (Nat.sub len 4) (Nat.add x0 4) hi eHi) (dc2_2 c dExp s 4 x0 lo eLo))
    (dc2_2 c dExp s len x0 N E) (Nat.ble len 4)
def dc2_4 (c : CkCtx) (dExp s len x0 N E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div N c.R8) fun hi => fN2 (Nat.sub N (Nat.mul hi c.R8)) fun lo =>
     fN2 (Nat.land E c.e8) fun eLo => fN2 (Nat.shiftRight E 14848) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc2_3 c dExp s (Nat.sub len 8) (Nat.add x0 8) hi eHi) (dc2_3 c dExp s 8 x0 lo eLo))
    (dc2_3 c dExp s len x0 N E) (Nat.ble len 8)
def dc2_5 (c : CkCtx) (dExp s N E : ℕ) : Bool :=
  let len := Nat.succ s
  Bool.rec (motive := fun _ => Bool)
    (fN2 (Nat.div N c.R16) fun hi => fN2 (Nat.sub N (Nat.mul hi c.R16)) fun lo =>
     fN2 (Nat.land E c.e16) fun eLo => fN2 (Nat.shiftRight E 29696) fun eHi =>
     Bool.rec (motive := fun _ => Bool) false (dc2_4 c dExp s (Nat.sub len 16) 16 hi eHi) (dc2_4 c dExp s 16 0 lo eLo))
    (dc2_4 c dExp s len 0 N E) (Nat.ble len 16)

theorem sub_mul_div_eq_mod (n d : ℕ) : Nat.sub n (Nat.mul (Nat.div n d) d) = n % d := by
  have := Nat.div_add_mod n d; rw [mul_comm] at this; change n - (n / d) * d = n % d; omega

theorem nat_shr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nat_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem land_two_pow_sub_one (e k : ℕ) : Nat.land e (Nat.shiftLeft 1 k - 1) = e % 2 ^ k := by
  have h1 : Nat.shiftLeft 1 k = 2 ^ k := by simpa using Nat.shiftLeft_eq 1 k
  rw [h1, show Nat.land e (2 ^ k - 1) = e &&& (2 ^ k - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem dc1_step {B dExp step : ℕ} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (hstep : ∀ len qExp n e, P len qExp n e → ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp)
    (len qExp n e : ℕ) (h1 : P step qExp (n % B ^ step) (e % P64 ^ step))
    (h2 : P (len - step) (qExp + 10 * step) (n / B ^ step) (e / P64 ^ step)) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  intro z hz
  by_cases hzs : z < step
  · have := hstep step qExp (n % B ^ step) (e % P64 ^ step) h1 z hzs
    rwa [mod_dig n hzs, mod_dig e hzs] at this
  · have := hstep (len - step) (qExp + 10 * step) (n / B ^ step) (e / P64 ^ step) h2 (z - step) (by omega)
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show step + (z - step) = z by omega, show qExp + 10 * step + 10 * (z - step) = qExp + 10 * z by omega] at this
    exact this

theorem ck1_of_forall {B P D n Q N E : ℕ}
    (h : ∀ z < n, N / B ^ z % B * (Q * 1024 ^ z) ≤ E / P ^ z % P * D) :
    ck1 B P D n Q N E = true := by
  have gen : ∀ (l : List ℕ) (Q N E : ℕ),
      (∀ z < l.length, N / B ^ z % B * (Q * 1024 ^ z) ≤ E / P ^ z % P * D) →
      (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
        (fun _ _ ih Q N E => cond (Nat.ble (Nat.mul (Nat.mod N B) Q) (Nat.mul (Nat.mod E P) D))
          (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N B) fun N => fN (Nat.div E P) fun E => ih Q N E) false) l : ℕ → ℕ → ℕ → Bool) Q N E = true := fun l => by
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons _ l ih =>
      intro Q N E hall
      change cond (Nat.ble (N % B * Q) (E % P * D)) (fN _ fun _ => fN _ fun _ => fN _ fun _ => _) false = true
      have h0 := hall 0 (by simp)
      simp only [pow_zero, Nat.div_one, mul_one] at h0
      rw [Nat.ble_eq.mpr h0]; simp only [cond, fN_eq]
      refine ih _ _ _ fun z hz => ?_
      have h1 := hall (z + 1) (by simpa using hz)
      simpa only [nat_div, Nat.mul_eq, Nat.div_div_eq_div_mul, ← pow_succ', mul_assoc Q] using h1
  exact gen (List.range n) Q N E (by simpa using h)

theorem ck2_of_forall {B P D s Q N E : ℕ} (hs : s < 29)
    (h : ∀ x z, x + z ≤ s → N / B ^ (29 * x + z) % B * (Q * 1024 ^ (x + z)) ≤ E / P ^ (29 * x + z) % P * D) :
    ck2 B P D (B ^ 29) (P ^ 29) s Q N E = true := by
  have gen : ∀ (n a Q N E : ℕ),
      (∀ x < n, ∀ z, a + x + z ≤ s → N / B ^ (29 * x + z) % B * (Q * 1024 ^ (x + z)) ≤ E / P ^ (29 * x + z) % P * D) →
      (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
        (fun x _ ih Q N E => cond (fN (Nat.mod N (B ^ 29)) fun n => fN (Nat.mod E (P ^ 29)) fun m => ck1 B P D (Nat.sub (Nat.succ s) x) Q n m)
          (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N (B ^ 29)) fun N => fN (Nat.div E (P ^ 29)) fun E => ih Q N E) false) (List.range' a n) : ℕ → ℕ → ℕ → Bool) Q N E = true := fun n => by
    induction n with
    | zero => intro _ _ _ _ _; rfl
    | succ n ih =>
      intro a Q N E hall
      change cond (fN _ fun _ => fN _ fun _ => ck1 B P D (Nat.sub (Nat.succ s) a) Q _ _) (fN _ fun _ => fN _ fun _ => fN _ fun _ => _) false = true
      rw [fN_eq, fN_eq, fN_eq, fN_eq, fN_eq]
      have hrow : ck1 B P D (Nat.sub (Nat.succ s) a) Q (Nat.mod N (B ^ 29)) (Nat.mod E (P ^ 29)) = true := by
        refine ck1_of_forall fun z hz => ?_
        have hz' : z < s + 1 - a := by simpa only [Nat.sub_eq] using hz
        have h0 := hall 0 (by omega) z (by omega)
        simp only [mul_zero, zero_add] at h0
        rwa [nat_mod, nat_mod, mod_dig N (by omega), mod_dig E (by omega)]
      rw [hrow]; simp only [cond]
      refine ih (a + 1) _ _ _ fun x hx z hz => ?_
      have h1 := hall (x + 1) (by omega) z (by omega)
      simp only [nat_div, Nat.mul_eq]
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
           show 29 + (29 * x + z) = 29 * (x + 1) + z by ring, mul_assoc Q, ← pow_succ', show x + z + 1 = x + 1 + z by ring]
  unfold ck2
  rw [List.range_eq_range']
  exact gen (s + 1) 0 Q N E fun x _ z hz => h x z (by omega)

structure CkCtxOk (c : CkCtx) (B : ℕ) : Prop where
  hB1 : c.B1 = B
  hB2 : c.B2 = B ^ 2
  hB4 : c.B4 = B ^ 4
  hB8 : c.B8 = B ^ 8
  hB16 : c.B16 = B ^ 16
  hm1 : c.m1 = Nat.shiftLeft 1 64 - 1
  hm2 : c.m2 = Nat.shiftLeft 1 128 - 1
  hm4 : c.m4 = Nat.shiftLeft 1 256 - 1
  hm8 : c.m8 = Nat.shiftLeft 1 512 - 1
  hm16 : c.m16 = Nat.shiftLeft 1 1024 - 1
  hR1 : c.R1 = B ^ 29
  hR2 : c.R2 = (B ^ 29) ^ 2
  hR4 : c.R4 = (B ^ 29) ^ 4
  hR8 : c.R8 = (B ^ 29) ^ 8
  hR16 : c.R16 = (B ^ 29) ^ 16
  he1 : c.e1 = Nat.shiftLeft 1 1856 - 1
  he2 : c.e2 = Nat.shiftLeft 1 3712 - 1
  he4 : c.e4 = Nat.shiftLeft 1 7424 - 1
  he8 : c.e8 = Nat.shiftLeft 1 14848 - 1
  he16 : c.e16 = Nat.shiftLeft 1 29696 - 1

theorem P64_eq : P64 = 2 ^ 64 := by unfold P64; norm_num
theorem Q40_eq : Q40 = 2 ^ 40 := by unfold Q40; norm_num

theorem pow2_eq_P64_pow (k m : ℕ) (h : k = 64 * m) : (2 : ℕ) ^ k = P64 ^ m := by
  rw [P64_eq, ← pow_mul, h]

theorem pow2_eq_P64_29_pow (k m : ℕ) (h : k = 64 * 29 * m) : (2 : ℕ) ^ k = (P64 ^ 29) ^ m := by
  rw [P64_eq, ← pow_mul, ← pow_mul, h, mul_assoc]

theorem dc1_0_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_0 c dExp len qExp n e = true) (hlen : len ≤ 1) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  intro z hz
  have hz0 : z = 0 := by omega
  subst hz0
  unfold dc1_0 at h
  rw [bool_rec_eq, if_neg (by intro heq; have := Nat.eq_of_beq_eq_true heq; omega)] at h
  have h1 := slotOkFast_ok h
  rw [hc.hm1, land_two_pow_sub_one, ← P64_eq] at h1
  simp only [pow_zero, Nat.div_one, mul_zero, add_zero]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mod_le n B)) h1

theorem dc1_1_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_1 c dExp len qExp n e = true) (hlen : len ≤ 2) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  unfold dc1_1 at h
  rw [bool_rec_eq] at h
  split_ifs at h with h1
  · exact dc1_0_ok hc h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h
    split_ifs at h with hlo
    · intro z hz
      rcases z with _ | z
      · have hs := slotOkFast_ok hlo
        rw [hc.hB1, hc.hm1, land_two_pow_sub_one, ← P64_eq] at hs
        have hrem : Nat.sub n (Nat.mul (Nat.div n B) B) = n % B := sub_mul_div_eq_mod n B
        rw [hrem] at hs
        simpa using hs
      · have hz1 : z = 0 := by omega
        subst hz1
        have hs := slotOkFast_ok h
        rw [hc.hB1, hc.hm1, land_two_pow_sub_one, ← P64_eq, nat_shr, ← P64_eq] at hs
        simpa [pow_one, Nat.add_eq, nat_div] using le_trans (Nat.mul_le_mul_right _ (Nat.mod_le (n / B) B)) hs

theorem dc1_2_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_2 c dExp len qExp n e = true) (hlen : len ≤ 4) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  unfold dc1_2 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc1_1_ok hc h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc1_step (step := 2) (P := fun l q x y => dc1_1 c dExp l q x y = true ∧ l ≤ 2)
        (fun l q x y hp => dc1_1_ok hc hp.1 hp.2) len qExp n e ?_ ?_
      · rw [hc.hB2, hc.hm2, land_two_pow_sub_one, pow2_eq_P64_pow 128 2 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hB2, nat_shr, pow2_eq_P64_pow 128 2 rfl] at h
        exact ⟨h, by omega⟩

theorem dc1_3_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_3 c dExp len qExp n e = true) (hlen : len ≤ 8) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  unfold dc1_3 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc1_2_ok hc h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc1_step (step := 4) (P := fun l q x y => dc1_2 c dExp l q x y = true ∧ l ≤ 4)
        (fun l q x y hp => dc1_2_ok hc hp.1 hp.2) len qExp n e ?_ ?_
      · rw [hc.hB4, hc.hm4, land_two_pow_sub_one, pow2_eq_P64_pow 256 4 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hB4, nat_shr, pow2_eq_P64_pow 256 4 rfl] at h
        exact ⟨h, by omega⟩

theorem dc1_4_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_4 c dExp len qExp n e = true) (hlen : len ≤ 16) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  unfold dc1_4 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc1_3_ok hc h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc1_step (step := 8) (P := fun l q x y => dc1_3 c dExp l q x y = true ∧ l ≤ 8)
        (fun l q x y hp => dc1_3_ok hc hp.1 hp.2) len qExp n e ?_ ?_
      · rw [hc.hB8, hc.hm8, land_two_pow_sub_one, pow2_eq_P64_pow 512 8 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hB8, nat_shr, pow2_eq_P64_pow 512 8 rfl] at h
        exact ⟨h, by omega⟩

theorem dc1_5_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp len qExp n e : ℕ}
    (h : dc1_5 c dExp len qExp n e = true) (hlen : len ≤ 32) :
    ∀ z < len, (n / B ^ z % B) * 2 ^ (qExp + 10 * z) ≤ (e / P64 ^ z % P64) * 2 ^ dExp := by
  unfold dc1_5 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc1_4_ok hc h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc1_step (step := 16) (P := fun l q x y => dc1_4 c dExp l q x y = true ∧ l ≤ 16)
        (fun l q x y hp => dc1_4_ok hc hp.1 hp.2) len qExp n e ?_ ?_
      · rw [hc.hB16, hc.hm16, land_two_pow_sub_one, pow2_eq_P64_pow 1024 16 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hB16, nat_shr, pow2_eq_P64_pow 1024 16 rfl] at h
        exact ⟨h, by omega⟩

theorem dc2_step {B dExp s step : ℕ} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (hstep : ∀ len x0 N E, P len x0 N E → ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp)
    (hs : s < 29) (len x0 N E : ℕ)
    (h1 : P step x0 (N % (B ^ 29) ^ step) (E % (P64 ^ 29) ^ step))
    (h2 : P (len - step) (x0 + step) (N / (B ^ 29) ^ step) (E / (P64 ^ 29) ^ step)) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  intro dx hdx z hz
  by_cases hds : dx < step
  · have := hstep step x0 _ _ h1 dx hds z hz
    rw [← pow_mul, ← pow_mul, mod_dig N (by omega), mod_dig E (by omega)] at this
    exact this
  · have := hstep (len - step) (x0 + step) _ _ h2 (dx - step) (by omega) z (by omega)
    rw [← pow_mul, ← pow_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show 29 * step + (29 * (dx - step) + z) = 29 * dx + z by omega,
        show x0 + step + (dx - step) + z = x0 + dx + z by omega] at this
    exact this

theorem dc2_0_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s len x0 N E : ℕ}
    (hs : s < 29) (h : dc2_0 c dExp s len x0 N E = true) (hlen : len ≤ 1) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  intro dx hdx z hz
  have hdx0 : dx = 0 := by omega
  subst hdx0
  unfold dc2_0 at h
  rw [bool_rec_eq, if_neg (by intro heq; have := Nat.eq_of_beq_eq_true heq; omega)] at h
  have h1 := dc1_5_ok hc h (by simp only [Nat.sub_eq]; omega) z (by simp only [Nat.sub_eq]; omega)
  rw [hc.he1, land_two_pow_sub_one, pow2_eq_P64_pow 1856 29 rfl,
      mod_dig E (by omega)] at h1
  simpa [Nat.add_eq, Nat.mul_eq, show 40 + 10 * x0 + 10 * z = 40 + 10 * (x0 + 0 + z) by ring] using h1

theorem dc2_1_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s len x0 N E : ℕ}
    (hs : s < 29) (h : dc2_1 c dExp s len x0 N E = true) (hlen : len ≤ 2) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  unfold dc2_1 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc2_0_ok hc hs h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc2_step (step := 1) (P := fun l x n e => l ≤ 1 ∧ (l = 1 → dc1_5 c dExp (Nat.sub (Nat.succ s) x) (Nat.add 40 (Nat.mul 10 x)) n (Nat.land e c.e1) = true))
        (fun l x n e hp dx hdx z hz => ?_) hs len x0 N E ?_ ?_
      · have hdx0 : dx = 0 := by omega
        subst hdx0
        have hl1 : l = 1 := by omega
        have h1 := dc1_5_ok hc (hp.2 hl1) (by simp only [Nat.sub_eq]; omega) z (by simp only [Nat.sub_eq]; omega)
        rw [hc.he1, land_two_pow_sub_one, pow2_eq_P64_pow 1856 29 rfl, mod_dig e (by omega)] at h1
        simpa [Nat.add_eq, Nat.mul_eq, show 40 + 10 * x + 10 * z = 40 + 10 * (x + 0 + z) by ring] using h1
      · refine ⟨le_rfl, fun _ => ?_⟩
        rw [hc.hR1] at hlo
        rw [hc.he1, land_two_pow_sub_one, pow2_eq_P64_pow 1856 29 rfl] at hlo ⊢
        rw [sub_mul_div_eq_mod] at hlo
        simpa [pow_one, Nat.mod_mod] using hlo
      · refine ⟨by omega, fun _ => ?_⟩
        unfold dc2_0 at h; simp only [bool_rec_eq] at h
        rw [hc.hR1, nat_shr, pow2_eq_P64_pow 1856 29 rfl] at h
        simpa [pow_one, nat_div] using h

theorem dc2_2_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s len x0 N E : ℕ}
    (hs : s < 29) (h : dc2_2 c dExp s len x0 N E = true) (hlen : len ≤ 4) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  unfold dc2_2 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc2_1_ok hc hs h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc2_step (step := 2) (P := fun l x n e => dc2_1 c dExp s l x n e = true ∧ l ≤ 2)
        (fun l x n e hp => dc2_1_ok hc hs hp.1 hp.2) hs len x0 N E ?_ ?_
      · rw [hc.hR2, hc.he2, land_two_pow_sub_one, pow2_eq_P64_29_pow 3712 2 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hR2, nat_shr, pow2_eq_P64_29_pow 3712 2 rfl] at h
        exact ⟨h, by omega⟩

theorem dc2_3_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s len x0 N E : ℕ}
    (hs : s < 29) (h : dc2_3 c dExp s len x0 N E = true) (hlen : len ≤ 8) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  unfold dc2_3 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc2_2_ok hc hs h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc2_step (step := 4) (P := fun l x n e => dc2_2 c dExp s l x n e = true ∧ l ≤ 4)
        (fun l x n e hp => dc2_2_ok hc hs hp.1 hp.2) hs len x0 N E ?_ ?_
      · rw [hc.hR4, hc.he4, land_two_pow_sub_one, pow2_eq_P64_29_pow 7424 4 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hR4, nat_shr, pow2_eq_P64_29_pow 7424 4 rfl] at h
        exact ⟨h, by omega⟩

theorem dc2_4_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s len x0 N E : ℕ}
    (hs : s < 29) (h : dc2_4 c dExp s len x0 N E = true) (hlen : len ≤ 16) :
    ∀ dx < len, ∀ z, x0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (x0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
  unfold dc2_4 at h; rw [bool_rec_eq] at h; split_ifs at h with h1
  · exact dc2_3_ok hc hs h (Nat.le_of_ble_eq_true h1)
  · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
    · refine dc2_step (step := 8) (P := fun l x n e => dc2_3 c dExp s l x n e = true ∧ l ≤ 8)
        (fun l x n e hp => dc2_3_ok hc hs hp.1 hp.2) hs len x0 N E ?_ ?_
      · rw [hc.hR8, hc.he8, land_two_pow_sub_one, pow2_eq_P64_29_pow 14848 8 rfl] at hlo
        rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
      · rw [hc.hR8, nat_shr, pow2_eq_P64_29_pow 14848 8 rfl] at h
        exact ⟨h, by omega⟩

theorem dc2_5_ok {c : CkCtx} {B : ℕ} (hc : CkCtxOk c B) {dExp s N E : ℕ}
    (hs : s < 29) (h : dc2_5 c dExp s N E = true) :
    ck2 B P64 (2 ^ dExp) (B ^ 29) (P64 ^ 29) s Q40 N E = true := by
  refine ck2_of_forall hs fun x z hxz => ?_
  have hall : ∀ dx < s + 1, ∀ z, 0 + dx + z ≤ s →
      (N / B ^ (29 * dx + z) % B) * 2 ^ (40 + 10 * (0 + dx + z)) ≤ (E / P64 ^ (29 * dx + z) % P64) * 2 ^ dExp := by
    unfold dc2_5 at h; dsimp only at h; rw [bool_rec_eq] at h; split_ifs at h with h1
    · exact dc2_4_ok hc hs h (Nat.le_of_ble_eq_true h1)
    · rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h; split_ifs at h with hlo
      · refine dc2_step (step := 16) (P := fun l x0 n e => dc2_4 c dExp s l x0 n e = true ∧ l ≤ 16)
          (fun l x0 n e hp => dc2_4_ok hc hs hp.1 hp.2) hs (s + 1) 0 N E ?_ ?_
        · rw [hc.hR16, hc.he16, land_two_pow_sub_one, pow2_eq_P64_29_pow 29696 16 rfl] at hlo
          rw [sub_mul_div_eq_mod] at hlo; exact ⟨hlo, le_rfl⟩
        · rw [hc.hR16, nat_shr, pow2_eq_P64_29_pow 29696 16 rfl] at h
          exact ⟨h, by omega⟩
  have h1 := hall x (by omega) z (by omega)
  rwa [zero_add, pow_add 2 40, ← Q40_eq, pow_mul, show (2 : ℕ) ^ 10 = 1024 by norm_num] at h1

/-! ### Final glue: `kyU8V` → `kyU`, `rowTFV` → `rowT`, `chT_of_fast3` -/

theorem eval_weights_eq (S R : List ℕ) {d : ℕ} (hd : d ≤ 3) (g : List ℕ) :
    let s0 := P512G.get 0 S 0; let s1 := P512G.get 0 S 1; let s2 := P512G.get 0 S 2; let s3 := P512G.get 0 S 3; let s4 := P512G.get 0 S 4
    let r1 := P512G.get 0 R 1; let r2 := P512G.get 0 R 2; let r3 := P512G.get 0 R 3; let r4 := P512G.get 0 R 4
    let c1 := if 1 ≤ d then s0 else 0
    let c2 := if 2 ≤ d then s1 else 0
    let c3 := if 3 ≤ d then s2 else 0
    let p2S := if d = 0 then s1 else 0
    let p3S := if d ≤ 1 then s2 else 0
    let p4S := if d ≤ 2 then s3 else 0
    let p2R := if d = 0 then r1 else 0
    let p3R := if d ≤ 1 then r2 else 0
    let p4R := if d ≤ 2 then r3 else 0
    evalG1 c1 c2 c3 0 0 0 0 0 0 false g.tail = gc d S g ∧
    evalG1 c1 (c2 + p2S) (c3 + p3S) p4S s4 0 0 0 0 false g.tail = g1 d S S g ∧
    evalG1 c1 (c2 + p2R) (c3 + p3R) p4R r4 0 0 0 0 false g.tail = g1 d S R g ∧
    evalG1 0 p2R p3R p4R r4 0 0 0 0 false g.tail = gp d 1 R g ∧
    evalG1 c1 (c2 + p2S) (c3 + p3S) p4S s4 p2R p3R p4R r4 true g.tail = g2 d S S R g ∧
    evalG1 c1 (c2 + p2R) (c3 + p3R) p4R r4 p2S p3S p4S s4 true g.tail = g2 d S R S g := by
  dsimp only
  rw [evalG1_false_eq, evalG1_false_eq, evalG1_false_eq, evalG1_false_eq, evalG1_true_eq, evalG1_true_eq]
  interval_cases d <;>
    (unfold P512G.g2 g1 gc gp lvs tab;
     simp only [mp_eq, an_eq, zero_add,
       show List.range 0 = [] from rfl, show List.range 1 = [0] from rfl,
       show List.range 2 = [0, 1] from rfl, show List.range 3 = [0, 1, 2] from rfl,
       List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
       Nat.add_eq, Nat.mul_eq, Nat.le_refl, Nat.zero_le,
       show (1 : ℕ) ≤ 0 ↔ False by decide, show (2 : ℕ) ≤ 0 ↔ False by decide, show (3 : ℕ) ≤ 0 ↔ False by decide,
       show (2 : ℕ) ≤ 1 ↔ False by decide, show (3 : ℕ) ≤ 1 ↔ False by decide, show (3 : ℕ) ≤ 2 ↔ False by decide,
       show (1 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 0 ↔ False by decide, show (3 : ℕ) = 0 ↔ False by decide,
       show (1 : ℕ) ≤ 2 ↔ True by decide, show (1 : ℕ) ≤ 3 ↔ True by decide, show (2 : ℕ) ≤ 3 ↔ True by decide,
       ↓reduceIte];
     refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩)

theorem kyGoAsV_succ (U : List ℕ) (d m nAs : ℕ)
    (fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS : List ℕ → ℕ)
    (sbRng sd0 sde : List (List ℕ)) (sx0 sxe lnLvs : List ℕ)
    (G : List T4) (C : List (List T4)) (iA' : ℕ) (acc : K8V) :
    kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C (iA' + 1) acc =
    let idx := nAs - (iA' + 1)
    let As := P512G.get [] sbRng idx
    let lnA := lnL As
    let sh := shL 29 U d As
    let shSd0 := tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then sh else bcP 29 sh (P512G.get [] sd0 i)
    let shSx0 := if d = 0 then sx0 else if d = 3 then sh else bcP 29 sh sx0
    let Gi := P512G.get [] G idx
    let G0 := P512G.get [] Gi 0
    let G1 := P512G.get [] Gi 1
    let Ci := P512G.get [] C idx
    let oG2SSR := tab m fun i => xT8V fG2SSR (P512G.get [] G0 i)
    let oG2SRS := tab m fun j => xT8V fG2SRS (P512G.get [] G0 j)
    let oMat := if m ≤ 1 then [] else oTMatV m fG1SS fGp1R Ci
    let p0 := kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat m acc.k00 acc.k10
    let p12 := kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 m acc.k01 acc.k11 acc.k02 acc.k12
    let o3 := xT8V fGc (P512G.get [] G0 0)
    let F3 := if d = 3 then sh else bcP 29 shSx0 sxe
    let acc' := if lnA % 2 = 0
      then ⟨p0.1, p12.1, p12.2.2.1, (o3, F3) :: acc.k03, p0.2, p12.2.1, p12.2.2.2, acc.k13⟩
      else ⟨p0.1, p12.1, p12.2.2.1, acc.k03, p0.2, p12.2.1, p12.2.2.2, (o3, F3) :: acc.k13⟩
    kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C iA' acc' := by
  have h1 : kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C (iA' + 1) acc =
      fN2 (Nat.sub nAs (Nat.succ iA')) fun idx =>
      fL2 (P512G.get [] sbRng idx) fun As =>
      fN2 (lnL As) fun lnA =>
      fL2 (shL 29 U d As) fun sh =>
      fLL2 (tab m fun i => Bool.rec (Bool.rec (bcP 29 sh (P512G.get [] sd0 i)) sh (Nat.beq d 3)) (P512G.get [] sd0 i) (Nat.beq d 0)) fun shSd0 =>
      fL2 (Bool.rec (Bool.rec (bcP 29 sh sx0) sh (Nat.beq d 3)) sx0 (Nat.beq d 0)) fun shSx0 =>
      let Gi := P512G.get [] G idx
      let G0 := P512G.get [] Gi 0
      let G1 := P512G.get [] Gi 1
      let Ci := P512G.get [] C idx
      fLV8 (tab m fun i => xT8V fG2SSR (P512G.get [] G0 i)) fun oG2SSR =>
      fLV8 (tab m fun j => xT8V fG2SRS (P512G.get [] G0 j)) fun oG2SRS =>
      fLLV8 (Bool.rec (oTMatV m fG1SS fGp1R Ci) [] (Nat.ble m 1)) fun oMat =>
      Prod.rec (fun k00 k10 =>
        Prod.rec (fun k01 rest1 => Prod.rec (fun k11 rest2 => Prod.rec (fun k02 k12 =>
          let o3 := xT8V fGc (P512G.get [] G0 0)
          fL2 (Bool.rec (bcP 29 shSx0 sxe) sh (Nat.beq d 3)) fun F3 =>
          let acc' := Bool.rec
            ⟨k00, k01, k02, acc.k03, k10, k11, k12, (o3, F3) :: acc.k13⟩
            ⟨k00, k01, k02, (o3, F3) :: acc.k03, k10, k11, k12, acc.k13⟩
            (Nat.beq (Nat.mod lnA 2) 0)
          kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C iA' acc')
          rest2) rest1)
          (kyGoC12V d lnA fG1SS fG1SR lnLvs sh shSx0 sxe shSd0 sde G1 m acc.k01 acc.k11 acc.k02 acc.k12))
        (kyGoIV d m lnA lnLvs sh shSd0 sde oG2SSR oG2SRS oMat m acc.k00 acc.k10) := rfl
  rw [h1]
  rw [fN2_eq, fL2_eq, fN2_eq, fL2_eq, fLL2_eq, fL2_eq, fLV8_eq, fLV8_eq, fLLV8_eq]
  dsimp only
  rw [fL2_eq, bool_rec_beq, bool_rec_beq, bool_rec_beq, bool_rec_beq]
  have hble : ∀ (α : Type) (f t : α) (a b : ℕ), Bool.rec (motive := fun _ => α) f t (Nat.ble a b) = if a ≤ b then t else f := fun α f t a b => by
    by_cases h : a ≤ b <;> simp [bool_rec_eq, h]
  rw [hble]
  have htab : (tab m fun i => Bool.rec (Bool.rec (bcP 29 (shL 29 U d (P512G.get [] sbRng (Nat.sub nAs (Nat.succ iA')))) (P512G.get [] sd0 i)) (shL 29 U d (P512G.get [] sbRng (Nat.sub nAs (Nat.succ iA')))) (Nat.beq d 3)) (P512G.get [] sd0 i) (Nat.beq d 0)) =
      (tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then shL 29 U d (P512G.get [] sbRng (Nat.sub nAs (Nat.succ iA'))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (Nat.sub nAs (Nat.succ iA')))) (P512G.get [] sd0 i)) := by
    unfold tab; rw [mp_eq, mp_eq]; refine List.map_congr_left fun i _ => ?_
    rw [bool_rec_beq, bool_rec_beq]
  rw [htab]; rfl

theorem bool_rec_ble {α : Type} (f t : α) (a b : ℕ) :
    Bool.rec (motive := fun _ => α) f t (Nat.ble a b) = if a ≤ b then t else f := by
  by_cases h : a ≤ b <;> simp [bool_rec_eq, h]

theorem sdL_len (n : ℕ) (U : List ℕ) (d l : ℕ) (A : List ℕ) : (sdL n U d l A).length = n := prL_len n _
theorem sxL_len (n : ℕ) (U : List ℕ) (d l : ℕ) : (sxL n U d l).length = n := prL_len n _
theorem shL_len (n : ℕ) (U : List ℕ) (d : ℕ) (A : List ℕ) : (shL n U d A).length = n := prL_len n _

theorem kyBU_hA_terms (U : List ℕ) {e d : ℕ} (he16 : e < 16) (hd : d ≤ 3)
    (hU0 : P512G.get 0 U 0 = 0) (hUe : P512G.get 0 U e = 0)
    (S R As : List ℕ) (hAs0 : d = 0 → As = []) (Gi : T4) (Ci : List T4) {a : ℕ} (ha : a < 8) (b : ℕ) :
    let m := 2 ^ (3 - d)
    let sbLvs := sbs (lvs d)
    let lnLvs := tab m fun i => lnL (P512G.get [] sbLvs i)
    let sd0 := tab m fun i => sdL 29 U d 0 (P512G.get [] sbLvs i)
    let sde := tab m fun j => sdL 29 U d e (P512G.get [] sbLvs j)
    let sx0 := sxL 29 U d 0
    let sxe := sxL 29 U d e
    let sh := shL 29 U d As
    let shSd0 := tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then sh else bcP 29 sh (P512G.get [] sd0 i)
    let shSx0 := if d = 0 then sx0 else if d = 3 then sh else bcP 29 sh sx0
    let s0 := P512G.get 0 S 0; let s1 := P512G.get 0 S 1; let s2 := P512G.get 0 S 2; let s3 := P512G.get 0 S 3; let s4 := P512G.get 0 S 4
    let r1 := P512G.get 0 R 1; let r2 := P512G.get 0 R 2; let r3 := P512G.get 0 R 3; let r4 := P512G.get 0 R 4
    let c1 := if 1 ≤ d then s0 else 0; let c2 := if 2 ≤ d then s1 else 0; let c3 := if 3 ≤ d then s2 else 0
    let p2S := if d = 0 then s1 else 0; let p3S := if d ≤ 1 then s2 else 0; let p4S := if d ≤ 2 then s3 else 0
    let p2R := if d = 0 then r1 else 0; let p3R := if d ≤ 1 then r2 else 0; let p4R := if d ≤ 2 then r3 else 0
    let fGc := evalG1 c1 c2 c3 0 0 0 0 0 0 false
    let fG1SS := evalG1 c1 (c2 + p2S) (c3 + p3S) p4S s4 0 0 0 0 false
    let fG1SR := evalG1 c1 (c2 + p2R) (c3 + p3R) p4R r4 0 0 0 0 false
    let fGp1R := evalG1 0 p2R p3R p4R r4 0 0 0 0 false
    let fG2SSR := evalG1 c1 (c2 + p2S) (c3 + p3S) p4S s4 p2R p3R p4R r4 true
    let fG2SRS := evalG1 c1 (c2 + p2R) (c3 + p3R) p4R r4 p2S p3S p4S s4 true
    let G0 := P512G.get [] Gi 0; let G1 := P512G.get [] Gi 1
    let oG2SSR := tab m fun i => xT8V fG2SSR (P512G.get [] G0 i)
    let oG2SRS := tab m fun j => xT8V fG2SRS (P512G.get [] G0 j)
    let oMat := if m ≤ 1 then [] else oTMatV m fG1SS fGp1R Ci
    let L := kyBU 8 29 U e d S R As Gi Ci
    (∀ s ∈ ({0, 1} : Finset ℕ),
      (L.map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 0 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum =
      ((List.range m).flatMap fun i => (List.range m).map fun j =>
        let sg := (lnL As + (P512G.get 0 lnLvs i + P512G.get 0 lnLvs j)) % 2
        let o := if j = 0 then P512G.get V8.zero oG2SSR i else if i = 0 then P512G.get V8.zero oG2SRS j else P512G.get V8.zero (P512G.get [] oMat i) j
        let F := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) (P512G.get [] sde j)
        if sg = s then o.getA a * P512G.get 0 F b else 0).sum) ∧
    (∀ s ∈ ({0, 1} : Finset ℕ),
      (L.map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 1 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum =
      ((List.range m).map fun i =>
        let sg := (lnL As + P512G.get 0 lnLvs i + 1) % 2
        let F1 := if d = 3 then sh else bcP 29 (P512G.get [] shSd0 i) sxe
        if sg = s then (xT8V fG1SS (P512G.get [] G1 i)).getA a * P512G.get 0 F1 b else 0).sum) ∧
    (∀ s ∈ ({0, 1} : Finset ℕ),
      (L.map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 2 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum =
      ((List.range m).map fun i =>
        let sg := (lnL As + P512G.get 0 lnLvs i + 1) % 2
        let F2 := if d = 3 then sh else bcP 29 shSx0 (P512G.get [] sde i)
        if sg = s then (xT8V fG1SR (P512G.get [] G1 i)).getA a * P512G.get 0 F2 b else 0).sum) ∧
    (∀ s ∈ ({0, 1} : Finset ℕ),
      (L.map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 3 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum =
      if lnL As % 2 = s then (xT8V fGc (P512G.get [] G0 0)).getA a * P512G.get 0 (if d = 3 then sh else bcP 29 shSx0 sxe) b else 0) := by
  dsimp only
  have hev := fun g => eval_weights_eq S R hd g
  have hGc : ∀ g, evalG1 (if 1 ≤ d then P512G.get 0 S 0 else 0) (if 2 ≤ d then P512G.get 0 S 1 else 0) (if 3 ≤ d then P512G.get 0 S 2 else 0) 0 0 0 0 0 0 false g.tail = gc d S g := fun g => (hev g).1
  have hG1SS : ∀ g, evalG1 (if 1 ≤ d then P512G.get 0 S 0 else 0) ((if 2 ≤ d then P512G.get 0 S 1 else 0) + if d = 0 then P512G.get 0 S 1 else 0) ((if 3 ≤ d then P512G.get 0 S 2 else 0) + if d ≤ 1 then P512G.get 0 S 2 else 0) (if d ≤ 2 then P512G.get 0 S 3 else 0) (P512G.get 0 S 4) 0 0 0 0 false g.tail = g1 d S S g := fun g => (hev g).2.1
  have hG1SR : ∀ g, evalG1 (if 1 ≤ d then P512G.get 0 S 0 else 0) ((if 2 ≤ d then P512G.get 0 S 1 else 0) + if d = 0 then P512G.get 0 R 1 else 0) ((if 3 ≤ d then P512G.get 0 S 2 else 0) + if d ≤ 1 then P512G.get 0 R 2 else 0) (if d ≤ 2 then P512G.get 0 R 3 else 0) (P512G.get 0 R 4) 0 0 0 0 false g.tail = g1 d S R g := fun g => (hev g).2.2.1
  have hGp1R : ∀ g, evalG1 0 (if d = 0 then P512G.get 0 R 1 else 0) (if d ≤ 1 then P512G.get 0 R 2 else 0) (if d ≤ 2 then P512G.get 0 R 3 else 0) (P512G.get 0 R 4) 0 0 0 0 false g.tail = gp d 1 R g := fun g => (hev g).2.2.2.1
  have hG2SSR : ∀ g, evalG1 (if 1 ≤ d then P512G.get 0 S 0 else 0) ((if 2 ≤ d then P512G.get 0 S 1 else 0) + if d = 0 then P512G.get 0 S 1 else 0) ((if 3 ≤ d then P512G.get 0 S 2 else 0) + if d ≤ 1 then P512G.get 0 S 2 else 0) (if d ≤ 2 then P512G.get 0 S 3 else 0) (P512G.get 0 S 4) (if d = 0 then P512G.get 0 R 1 else 0) (if d ≤ 1 then P512G.get 0 R 2 else 0) (if d ≤ 2 then P512G.get 0 R 3 else 0) (P512G.get 0 R 4) true g.tail = g2 d S S R g := fun g => (hev g).2.2.2.2.1
  have hG2SRS : ∀ g, evalG1 (if 1 ≤ d then P512G.get 0 S 0 else 0) ((if 2 ≤ d then P512G.get 0 S 1 else 0) + if d = 0 then P512G.get 0 R 1 else 0) ((if 3 ≤ d then P512G.get 0 S 2 else 0) + if d ≤ 1 then P512G.get 0 R 2 else 0) (if d ≤ 2 then P512G.get 0 R 3 else 0) (P512G.get 0 R 4) (if d = 0 then P512G.get 0 S 1 else 0) (if d ≤ 1 then P512G.get 0 S 2 else 0) (if d ≤ 2 then P512G.get 0 S 3 else 0) (P512G.get 0 S 4) true g.tail = g2 d S R S g := fun g => (hev g).2.2.2.2.2
  have hshSd0 : ∀ i < 2 ^ (3 - d),
      (if d = 0 then sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)
       else if d = 3 then shL 29 U d As
       else bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i))) =
      bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)) := by
    intro i _
    split_ifs with h0 h3
    · subst h0; rw [hAs0 rfl, shL_d0, bcP_one_left (by norm_num) _ (sdL_len 29 U 0 0 _)]
    · subst h3; rw [sdL_d3 U (by norm_num) hU0, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rfl
  have hshSx0 : (if d = 0 then sxL 29 U d 0 else if d = 3 then shL 29 U d As else bcP 29 (shL 29 U d As) (sxL 29 U d 0)) =
      bcP 29 (shL 29 U d As) (sxL 29 U d 0) := by
    split_ifs with h0 h3
    · subst h0; rw [hAs0 rfl, shL_d0, bcP_one_left (by norm_num) _ (sxL_len 29 U 0 0)]
    · subst h3; rw [sxL_d3, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rfl
  have hF0 : ∀ i < 2 ^ (3 - d), ∀ j < 2 ^ (3 - d),
      (if d = 3 then shL 29 U d As else bcP 29 (P512G.get [] (tab (2 ^ (3 - d)) fun i => if d = 0 then P512G.get [] (tab (2 ^ (3 - d)) fun i => sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)) i else if d = 3 then shL 29 U d As else bcP 29 (shL 29 U d As) (P512G.get [] (tab (2 ^ (3 - d)) fun i => sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)) i)) i) (P512G.get [] (tab (2 ^ (3 - d)) fun j => sdL 29 U d e (P512G.get [] (sbs (lvs d)) j)) j)) =
      bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i))) (sdL 29 U d e (P512G.get [] (sbs (lvs d)) j)) := by
    intro i hi j hj
    by_cases h3 : d = 3
    · rw [if_pos h3]; subst h3; rw [sdL_d3 U (by norm_num) hU0, sdL_d3 U he16 hUe, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _), bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rw [if_neg h3, get_tab [] _ hi, get_tab [] _ hi, get_tab [] _ hj, hshSd0 i hi]
  have hF1 : ∀ i < 2 ^ (3 - d),
      (if d = 3 then shL 29 U d As else bcP 29 (P512G.get [] (tab (2 ^ (3 - d)) fun i => if d = 0 then P512G.get [] (tab (2 ^ (3 - d)) fun i => sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)) i else if d = 3 then shL 29 U d As else bcP 29 (shL 29 U d As) (P512G.get [] (tab (2 ^ (3 - d)) fun i => sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i)) i)) i) (sxL 29 U d e)) =
      bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) i))) (sxL 29 U d e) := by
    intro i hi
    by_cases h3 : d = 3
    · rw [if_pos h3]; subst h3; rw [sdL_d3 U (by norm_num) hU0, sxL_d3, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _), bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rw [if_neg h3, get_tab [] _ hi, get_tab [] _ hi, hshSd0 i hi]
  have hF2 : ∀ i < 2 ^ (3 - d),
      (if d = 3 then shL 29 U d As else bcP 29 (if d = 0 then sxL 29 U d 0 else if d = 3 then shL 29 U d As else bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (P512G.get [] (tab (2 ^ (3 - d)) fun j => sdL 29 U d e (P512G.get [] (sbs (lvs d)) j)) i)) =
      bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sdL 29 U d e (P512G.get [] (sbs (lvs d)) i)) := by
    intro i hi
    by_cases h3 : d = 3
    · rw [if_pos h3]; subst h3; rw [sxL_d3, sdL_d3 U he16 hUe, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _), bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rw [if_neg h3, get_tab [] _ hi, hshSx0]
  have hF3 : (if d = 3 then shL 29 U d As else bcP 29 (if d = 0 then sxL 29 U d 0 else if d = 3 then shL 29 U d As else bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sxL 29 U d e)) =
      bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sxL 29 U d e) := by
    by_cases h3 : d = 3
    · rw [if_pos h3]; subst h3; rw [sxL_d3, sxL_d3, bcP_one_right (by norm_num) _ (shL_len 29 U 3 _), bcP_one_right (by norm_num) _ (shL_len 29 U 3 _)]
    · rw [if_neg h3, hshSx0]
  have hnsb : nsb d = List.range (2 ^ (3 - d)) := rfl
  have hkyC : ∀ (sg c : ℕ) (o F : List ℕ) (s c' : ℕ),
      (if P512G.get 0 (P512G.get [] (kyC sg c o F) 0) 0 = s ∧ P512G.get 0 (P512G.get [] (kyC sg c o F) 0) 1 = c'
       then P512G.get 0 (P512G.get [] (kyC sg c o F) 1) a * P512G.get 0 (P512G.get [] (kyC sg c o F) 2) b else 0) =
      if sg % 2 = s ∧ c = c' then P512G.get 0 o a * P512G.get 0 F b else 0 := fun _ _ _ _ _ _ => rfl
  have hsum_zero : ∀ {α : Type} (l : List α), (l.map fun _ => (0 : ℕ)).sum = 0 := fun l => by
    induction l <;> simp [*]
  have hsum_flatMap : ∀ {α : Type} (l : List α) (f : α → List ℕ), (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
    induction l <;> simp [*]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s _
    unfold kyBU; rw [app_eq, fm_eq, app_eq, mp_eq, mp_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [List.map_flatMap, List.map_map, List.map_map]
    simp only [Function.comp_def, fL_eq, hkyC, Nat.add_eq]
    have z1 : (if lnL As % 2 = s ∧ 3 = 0 then P512G.get 0 (xT 8 (gc d S) (P512G.get [] (P512G.get [] Gi 0) 0)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sxL 29 U d e)) b else 0) = 0 := by simp
    have z2 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 1 = 0 then P512G.get 0 (xT 8 (g1 d S S) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) x))) (sxL 29 U d e)) b else 0).sum = 0 := by
      simp
    have z3 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 2 = 0 then P512G.get 0 (xT 8 (g1 d S R) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sdL 29 U d e (P512G.get [] (sbs (lvs d)) x))) b else 0).sum = 0 := by
      simp
    rw [z1, z2, z3, add_zero, add_zero, add_zero, hnsb]
    refine congrArg List.sum (List.flatMap_congr fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    rw [mp_eq, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    simp only [Function.comp_def, hkyC, and_true]
    rw [get_tab 0 _ hi', get_tab 0 _ hj', hF0 i hi' j hj']
    congr 2
    unfold P512G.p0; rw [cond_beq, cond_beq]
    by_cases hj0 : j = 0
    · rw [if_pos hj0, if_pos hj0, get_tab V8.zero _ hi']; exact (xT8V_eq _ _ hG2SSR _ ha).symm
    · rw [if_neg hj0, if_neg hj0]
      by_cases hi0 : i = 0
      · rw [if_pos hi0, if_pos hi0, get_tab V8.zero _ hj']; exact (xT8V_eq _ _ hG2SRS _ ha).symm
      · rw [if_neg hi0, if_neg hi0]
        have hmgt : ¬(2 ^ (3 - d) ≤ 1) := by omega
        rw [if_neg hmgt]
        exact (oTMatV_eq (2 ^ (3 - d)) _ _ _ _ hG1SS hGp1R Ci hi0 hi' hj0 hj' ha).symm
  · intro s _
    unfold kyBU; rw [app_eq, fm_eq, app_eq, mp_eq, mp_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [List.map_flatMap, List.map_map, List.map_map]
    have z0 : ((nsb d).flatMap fun i => (mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 1 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := by
      have : ∀ i, ((mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 1 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := fun i => by
        rw [mp_eq, List.map_map]; simp only [Function.comp_def, fL_eq, hkyC]; simp
      rw [hsum_flatMap]; simp only [this, hsum_zero]
    simp only [Function.comp_def, fL_eq, hkyC, Nat.add_eq] at z0 ⊢
    have z1 : (if lnL As % 2 = s ∧ 3 = 1 then P512G.get 0 (xT 8 (gc d S) (P512G.get [] (P512G.get [] Gi 0) 0)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sxL 29 U d e)) b else 0) = 0 := by simp
    have z3 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 2 = 1 then P512G.get 0 (xT 8 (g1 d S R) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sdL 29 U d e (P512G.get [] (sbs (lvs d)) x))) b else 0).sum = 0 := by
      simp
    rw [z0, z1, z3, zero_add, zero_add, add_zero, hnsb]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [and_true]
    rw [get_tab 0 _ hi', hF1 i hi', xT8V_eq _ _ hG1SS _ ha]
  · intro s _
    unfold kyBU; rw [app_eq, fm_eq, app_eq, mp_eq, mp_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [List.map_flatMap, List.map_map, List.map_map]
    have z0 : ((nsb d).flatMap fun i => (mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 2 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := by
      have : ∀ i, ((mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 2 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := fun i => by
        rw [mp_eq, List.map_map]; simp only [Function.comp_def, fL_eq, hkyC]; simp
      rw [hsum_flatMap]; simp only [this, hsum_zero]
    simp only [Function.comp_def, fL_eq, hkyC, Nat.add_eq] at z0 ⊢
    have z1 : (if lnL As % 2 = s ∧ 3 = 2 then P512G.get 0 (xT 8 (gc d S) (P512G.get [] (P512G.get [] Gi 0) 0)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sxL 29 U d e)) b else 0) = 0 := by simp
    have z2 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 1 = 2 then P512G.get 0 (xT 8 (g1 d S S) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) x))) (sxL 29 U d e)) b else 0).sum = 0 := by
      simp
    rw [z0, z1, z2, zero_add, zero_add, zero_add, hnsb]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [and_true]
    rw [get_tab 0 _ hi', hF2 i hi', xT8V_eq _ _ hG1SR _ ha]
  · intro s _
    unfold kyBU; rw [app_eq, fm_eq, app_eq, mp_eq, mp_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [List.map_flatMap, List.map_map, List.map_map]
    have z0 : ((nsb d).flatMap fun i => (mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 3 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := by
      have : ∀ i, ((mp (fun j => fL (P512G.get [] (sbs (lvs d)) i) fun K => fL (P512G.get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 8 d i j S R Gi Ci) (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 K)) (sdL 29 U d e L))) (nsb d)).map fun r => if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = 3 then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum = 0 := fun i => by
        rw [mp_eq, List.map_map]; simp only [Function.comp_def, fL_eq, hkyC]; simp
      rw [hsum_flatMap]; simp only [this, hsum_zero]
    simp only [Function.comp_def, fL_eq, hkyC, Nat.add_eq] at z0 ⊢
    have z2 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 1 = 3 then P512G.get 0 (xT 8 (g1 d S S) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sdL 29 U d 0 (P512G.get [] (sbs (lvs d)) x))) (sxL 29 U d e)) b else 0).sum = 0 := by
      simp
    have z3 : ((nsb d).map fun x => if (lnL As + lnL (P512G.get [] (sbs (lvs d)) x)).succ % 2 = s ∧ 2 = 3 then P512G.get 0 (xT 8 (g1 d S R) (P512G.get [] (P512G.get [] Gi 1) x)) a * P512G.get 0 (bcP 29 (bcP 29 (shL 29 U d As) (sxL 29 U d 0)) (sdL 29 U d e (P512G.get [] (sbs (lvs d)) x))) b else 0).sum = 0 := by
      simp
    rw [z0, z2, z3, zero_add, add_zero, add_zero]
    simp only [and_true]
    rw [hF3, xT8V_eq _ _ hGc _ ha]

def chTFast3 (B : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) (T : List (List ℕ)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (fN2 B fun B1 => fN2 (Nat.mul B1 B1) fun B2 => fN2 (Nat.mul B2 B2) fun B4 =>
     fN2 (Nat.mul B4 B4) fun B8 => fN2 (Nat.mul B8 B8) fun B16 =>
     fN2 (Nat.mul B16 (Nat.mul B8 (Nat.mul B4 B1))) fun R1 =>
     fN2 (Nat.mul R1 R1) fun R2 => fN2 (Nat.mul R2 R2) fun R4 =>
     fN2 (Nat.mul R4 R4) fun R8 => fN2 (Nat.mul R8 R8) fun R16 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 64) 1) fun m1 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 128) 1) fun m2 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 256) 1) fun m4 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 512) 1) fun m8 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 1024) 1) fun m16 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 1856) 1) fun e1 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 3712) 1) fun e2 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 7424) 1) fun e4 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 14848) 1) fun e8 =>
     fN2 (Nat.sub (Nat.shiftLeft 1 29696) 1) fun e16 =>
     let ctx : CkCtx := ⟨B1,B2,B4,B8,B16,m1,m2,m4,m8,m16,R1,R2,R4,R8,R16,e1,e2,e4,e8,e16⟩
     fL2 (mk W e R1 B1) fun W' => fL2 (mk W e 0 0) fun U =>
     fK8V (kyU8V W' U e d G C) fun K =>
     fL2 (powList2 (Nat.add (Nat.add R1 B1) 3) 29 1) fun pRB3 =>
     fL2 (powList2 (Nat.add B1 3) 29 1) fun pB3 =>
     Bool.rec (motive := fun _ => Bool) false
       (fN2 (sm W') fun sw =>
        fL2 (powList2 sw 29 1) fun swPows =>
        fL2 (P512G.get [] T 8) fun T8 =>
        al (fun s => dc2_5 ctx (Nat.mul 14 s) s (P512G.get 0 swPows s) (P512G.get 0 T8 s)) (List.range 29))
       (al (fun a =>
          fL2 (rowTFV (cc 29 28 a) a R1 B1 pRB3 pB3 K) fun l =>
          fL2 (P512G.get [] T a) fun Ta =>
          al (fun b =>
            fN2 (Nat.add a b) fun s =>
            fN2 (Nat.add (Nat.mul 9 (Nat.add a 2)) (Nat.mul 14 s)) fun dExp =>
            fN2 (P512G.get 0 l b) fun N =>
            dc2_5 ctx dExp s N (P512G.get 0 Ta b))
          (cols 29 28 a)) (List.range 8)))
    (ok0 8 512 28 B e W)

theorem kyU8V_buckets_eq (W' U : List ℕ) {e d : ℕ} (he16 : e < 16) (hd : d ≤ 3)
    (hU0 : P512G.get 0 U 0 = 0) (hUe : P512G.get 0 U e = 0)
    (G : List T4) (C : List (List T4)) {a : ℕ} (ha : a < 8) {n b : ℕ} (hb : b < n) :
    let K := kyU8V W' U e d G C
    let K0 := kyU 8 29 W' U e d G C
    bSum a b K.k00 = P512G.get 0 (hA n a 0 0 K0) b ∧
    bSum a b K.k01 = P512G.get 0 (hA n a 0 1 K0) b ∧
    bSum a b K.k02 = P512G.get 0 (hA n a 0 2 K0) b ∧
    bSum a b K.k03 = P512G.get 0 (hA n a 0 3 K0) b ∧
    bSum a b K.k10 = P512G.get 0 (hA n a 1 0 K0) b ∧
    bSum a b K.k11 = P512G.get 0 (hA n a 1 1 K0) b ∧
    bSum a b K.k12 = P512G.get 0 (hA n a 1 2 K0) b ∧
    bSum a b K.k13 = P512G.get 0 (hA n a 1 3 K0) b := by
  dsimp only
  rw [(hA_get n a 0 0 _ b hb).1, (hA_get n a 0 1 _ b hb).1, (hA_get n a 0 2 _ b hb).1, (hA_get n a 0 3 _ b hb).1,
      (hA_get n a 1 0 _ b hb).1, (hA_get n a 1 1 _ b hb).1, (hA_get n a 1 2 _ b hb).1, (hA_get n a 1 3 _ b hb).1]
  unfold kyU8V kyU
  rw [fL2_eq, fL2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq]
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq]
  rw [fN2_eq, fN2_eq, fLL2_eq, fLL2_eq, fLL2_eq, fLL2_eq, fL2_eq, fL2_eq, fL2_eq]
  rw [fL_eq, fL_eq, fm_eq]
  simp only [bool_rec_ble, bool_rec_beq, Nat.pow_eq, Nat.sub_eq, Nat.add_eq]
  set S := swL W' 0
  set R := swL W' e
  set m := 2 ^ (3 - d)
  set nAs := 2 ^ d
  set sbLvs := sbs (lvs d)
  set sbRng := sbs (List.range d)
  set sd0 := tab m fun i => sdL 29 U d 0 (P512G.get [] sbLvs i)
  set sde := tab m fun j => sdL 29 U d e (P512G.get [] sbLvs j)
  set sx0 := sxL 29 U d 0
  set sxe := sxL 29 U d e
  set lnLvs := tab m fun i => lnL (P512G.get [] sbLvs i)
  set c1 := if 1 ≤ d then P512G.get 0 S 0 else 0
  set c2 := if 2 ≤ d then P512G.get 0 S 1 else 0
  set c3 := if 3 ≤ d then P512G.get 0 S 2 else 0
  set p2S := if d = 0 then P512G.get 0 S 1 else 0
  set p3S := if d ≤ 1 then P512G.get 0 S 2 else 0
  set p4S := if d ≤ 2 then P512G.get 0 S 3 else 0
  set p2R := if d = 0 then P512G.get 0 R 1 else 0
  set p3R := if d ≤ 1 then P512G.get 0 R 2 else 0
  set p4R := if d ≤ 2 then P512G.get 0 R 3 else 0
  set fGc := evalG1 c1 c2 c3 0 0 0 0 0 0 false
  set fG1SS := evalG1 c1 (c2 + p2S) (c3 + p3S) p4S (P512G.get 0 S 4) 0 0 0 0 false
  set fG1SR := evalG1 c1 (c2 + p2R) (c3 + p3R) p4R (P512G.get 0 R 4) 0 0 0 0 false
  set fGp1R := evalG1 0 p2R p3R p4R (P512G.get 0 R 4) 0 0 0 0 false
  set fG2SSR := evalG1 c1 (c2 + p2S) (c3 + p3S) p4S (P512G.get 0 S 4) p2R p3R p4R (P512G.get 0 R 4) true
  set fG2SRS := evalG1 c1 (c2 + p2R) (c3 + p3R) p4R (P512G.get 0 R 4) p2S p3S p4S (P512G.get 0 S 4) true
  let term (s c idx : ℕ) : ℕ :=
    ((kyBU 8 29 U e d S R (P512G.get [] sbRng idx) (P512G.get [] G idx) (P512G.get [] C idx)).map fun r =>
      if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = c
      then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum
  have hgen : ∀ (k : ℕ) (hk : k ≤ nAs) (acc : K8V),
      let res := kyGoAsV U d m nAs fGc fG1SS fG1SR fGp1R fG2SSR fG2SRS sbRng sd0 sde sx0 sxe lnLvs G C k acc
      bSum a b res.k00 = bSum a b acc.k00 + ((List.range' (nAs - k) k).map (term 0 0)).sum ∧
      bSum a b res.k01 = bSum a b acc.k01 + ((List.range' (nAs - k) k).map (term 0 1)).sum ∧
      bSum a b res.k02 = bSum a b acc.k02 + ((List.range' (nAs - k) k).map (term 0 2)).sum ∧
      bSum a b res.k03 = bSum a b acc.k03 + ((List.range' (nAs - k) k).map (term 0 3)).sum ∧
      bSum a b res.k10 = bSum a b acc.k10 + ((List.range' (nAs - k) k).map (term 1 0)).sum ∧
      bSum a b res.k11 = bSum a b acc.k11 + ((List.range' (nAs - k) k).map (term 1 1)).sum ∧
      bSum a b res.k12 = bSum a b acc.k12 + ((List.range' (nAs - k) k).map (term 1 2)).sum ∧
      bSum a b res.k13 = bSum a b acc.k13 + ((List.range' (nAs - k) k).map (term 1 3)).sum := by
    intro k
    induction k with
    | zero => intro _ acc; dsimp only [kyGoAsV]; simp
    | succ k ih =>
      intro hk acc
      dsimp only
      rw [kyGoAsV_succ]
      dsimp only
      have hidx : nAs - (k + 1) + 1 = nAs - k := by omega
      have hAs0 : d = 0 → P512G.get [] sbRng (nAs - (k + 1)) = [] := by
        intro h0; subst h0; have : nAs - (k + 1) = 0 := by omega
        rw [this]; rfl
      have hbu := kyBU_hA_terms U he16 hd hU0 hUe S R (P512G.get [] sbRng (nAs - (k + 1))) hAs0 (P512G.get [] G (nAs - (k + 1))) (P512G.get [] C (nAs - (k + 1))) ha b
      dsimp only at hbu
      have hp0 := kyGoIV_sum d m (lnL (P512G.get [] sbRng (nAs - (k + 1)))) lnLvs (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))))
        (tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) (P512G.get [] sd0 i))
        sde (tab m fun i => xT8V fG2SSR (P512G.get [] (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 0) i))
        (tab m fun j => xT8V fG2SRS (P512G.get [] (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 0) j))
        (if m ≤ 1 then [] else oTMatV m fG1SS fGp1R (P512G.get [] C (nAs - (k + 1)))) m acc.k00 acc.k10 a b
      have hp12 := kyGoC12V_sum d (lnL (P512G.get [] sbRng (nAs - (k + 1)))) fG1SS fG1SR lnLvs
        (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))))
        (if d = 0 then sx0 else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) sx0)
        sxe
        (tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) (P512G.get [] sd0 i))
        sde (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 1) m acc.k01 acc.k11 acc.k02 acc.k12 a b
      dsimp only at hp0 hp12
      let p0 := kyGoIV d m (lnL (P512G.get [] sbRng (nAs - (k + 1)))) lnLvs (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))))
        (tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) (P512G.get [] sd0 i))
        sde (tab m fun i => xT8V fG2SSR (P512G.get [] (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 0) i))
        (tab m fun j => xT8V fG2SRS (P512G.get [] (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 0) j))
        (if m ≤ 1 then [] else oTMatV m fG1SS fGp1R (P512G.get [] C (nAs - (k + 1)))) m acc.k00 acc.k10
      let p12 := kyGoC12V d (lnL (P512G.get [] sbRng (nAs - (k + 1)))) fG1SS fG1SR lnLvs
        (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))))
        (if d = 0 then sx0 else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) sx0)
        sxe
        (tab m fun i => if d = 0 then P512G.get [] sd0 i else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) (P512G.get [] sd0 i))
        sde (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 1) m acc.k01 acc.k11 acc.k02 acc.k12
      let o3 := xT8V fGc (P512G.get [] (P512G.get [] (P512G.get [] G (nAs - (k + 1))) 0) 0)
      let F3 := if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))
        else bcP 29 (if d = 0 then sx0 else if d = 3 then shL 29 U d (P512G.get [] sbRng (nAs - (k + 1))) else bcP 29 (shL 29 U d (P512G.get [] sbRng (nAs - (k + 1)))) sx0) sxe
      let acc' : K8V := if lnL (P512G.get [] sbRng (nAs - (k + 1))) % 2 = 0
        then ⟨p0.1, p12.1, p12.2.2.1, (o3, F3) :: acc.k03, p0.2, p12.2.1, p12.2.2.2, acc.k13⟩
        else ⟨p0.1, p12.1, p12.2.2.1, acc.k03, p0.2, p12.2.1, p12.2.2.2, (o3, F3) :: acc.k13⟩
      have hih := ih (by omega) acc'
      dsimp only [acc', p0, p12, o3, F3] at hih
      rw [List.range'_succ, List.map_cons, List.sum_cons, hidx]
      have ht00 := hbu.1 0 (by simp)
      have ht10 := hbu.1 1 (by simp)
      have ht01 := hbu.2.1 0 (by simp)
      have ht11 := hbu.2.1 1 (by simp)
      have ht02 := hbu.2.2.1 0 (by simp)
      have ht12 := hbu.2.2.1 1 (by simp)
      have ht03 := hbu.2.2.2 0 (by simp)
      have ht13 := hbu.2.2.2 1 (by simp)
      by_cases hln : lnL (P512G.get [] sbRng (nAs - (k + 1))) % 2 = 0
      · have hln1 : ¬(lnL (P512G.get [] sbRng (nAs - (k + 1))) % 2 = 1) := by omega
        rw [if_pos hln] at hih ⊢
        dsimp only at hih ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hih.1, hp0.1]; dsimp only [term]; rw [ht00]; exact Nat.add_assoc _ _ _
        · rw [hih.2.1, hp12.1]; change _ = _ + (term 0 1 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht01]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.1, hp12.2.2.1]; change _ = _ + (term 0 2 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht02]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.1]; change _ = _ + (term 0 3 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht03, if_pos hln]
          simp only [bSum, List.map_cons, List.sum_cons]; rw [Nat.add_assoc]; exact Nat.add_left_comm _ _ _
        · rw [hih.2.2.2.2.1, hp0.2]; change _ = _ + (term 1 0 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht10]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.1, hp12.2.1]; change _ = _ + (term 1 1 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht11]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.2.1, hp12.2.2.2]; change _ = _ + (term 1 2 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht12]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.2.2]; change _ = _ + (term 1 3 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht13, if_neg hln1, zero_add]; rfl
      · have hln1 : lnL (P512G.get [] sbRng (nAs - (k + 1))) % 2 = 1 := by omega
        rw [if_neg hln] at hih ⊢
        dsimp only at hih ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hih.1, hp0.1]; dsimp only [term]; rw [ht00]; exact Nat.add_assoc _ _ _
        · rw [hih.2.1, hp12.1]; change _ = _ + (term 0 1 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht01]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.1, hp12.2.2.1]; change _ = _ + (term 0 2 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht02]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.1]; change _ = _ + (term 0 3 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht03, if_neg hln, zero_add]; rfl
        · rw [hih.2.2.2.2.1, hp0.2]; change _ = _ + (term 1 0 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht10]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.1, hp12.2.1]; change _ = _ + (term 1 1 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht11]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.2.1, hp12.2.2.2]; change _ = _ + (term 1 2 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht12]; exact Nat.add_assoc _ _ _
        · rw [hih.2.2.2.2.2.2.2]; change _ = _ + (term 1 3 (nAs - (k + 1)) + _); dsimp only [term]; rw [ht13, if_pos hln1]
          simp only [bSum, List.map_cons, List.sum_cons]; rw [Nat.add_assoc]; exact Nat.add_left_comm _ _ _
  have hfinal := hgen nAs le_rfl ⟨[], [], [], [], [], [], [], []⟩
  dsimp only at hfinal
  rw [Nat.sub_self, ← List.range_eq_range'] at hfinal
  have hflat : ∀ s c, ((List.range nAs).map (term s c)).sum =
      (((List.range nAs).flatMap fun i => fL (P512G.get [] sbRng i) fun As => kyBU 8 29 U e d S R As (P512G.get [] G i) (P512G.get [] C i)).map fun r =>
        if P512G.get 0 (P512G.get [] r 0) 0 = s ∧ P512G.get 0 (P512G.get [] r 0) 1 = c
        then P512G.get 0 (P512G.get [] r 1) a * P512G.get 0 (P512G.get [] r 2) b else 0).sum := fun s c => by
    have hsf : ∀ {α : Type} (l : List α) (f : α → List ℕ), (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
      induction l <;> simp [*]
    rw [List.map_flatMap, hsf]; simp only [fL_eq]; rfl
  simp only [bSum, List.map_nil, List.sum_nil, zero_add] at hfinal
  exact ⟨hfinal.1.trans (hflat 0 0), hfinal.2.1.trans (hflat 0 1), hfinal.2.2.1.trans (hflat 0 2), hfinal.2.2.2.1.trans (hflat 0 3),
         hfinal.2.2.2.2.1.trans (hflat 1 0), hfinal.2.2.2.2.2.1.trans (hflat 1 1), hfinal.2.2.2.2.2.2.1.trans (hflat 1 2), hfinal.2.2.2.2.2.2.2.trans (hflat 1 3)⟩

theorem rwS_four_eq (n a s R B : ℕ) (K : List (List (List ℕ))) {b : ℕ} (hb : b < n) :
    P512G.get 0 (rwS n a s [R + B, R, B, 0] K) b =
    (∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA n a s 0 K) k * (R + B) ^ (b - k))) +
    (∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA n a s 1 K) k * R ^ (b - k))) +
    (∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA n a s 2 K) k * B ^ (b - k))) +
    P512G.get 0 (hA n a s 3 K) b := by
  unfold rwS
  dsimp only
  simp only [fL_eq]
  rw [zA_get _ _ _ _ b hb, zA_get _ _ _ _ b hb, zA_get _ _ _ _ b hb, zA_get _ _ _ _ b hb, get_tab 0 _ hb]
  rw [itr_get (R + B) n _ (by rw [(hA_get n a s 0 K b hb).2]) b hb]
  rw [itr_get R n _ (by rw [(hA_get n a s 1 K b hb).2]) b hb]
  rw [itr_get B n _ (by rw [(hA_get n a s 2 K b hb).2]) b hb]
  rw [itr_get 0 n _ (by rw [(hA_get n a s 3 K b hb).2]) b hb]
  have hzero : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA n a s 3 K) k * 0 ^ (b - k)) = P512G.get 0 (hA n a s 3 K) b := by
    rw [sum_eq_single b]
    · simp
    · intro k hk hne; have hk' := mem_range.mp hk; rw [zero_pow (by omega)]; simp
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [hzero]; ring

theorem chT_of_fast3 {B : ℕ} {W : List ℕ} {e d : ℕ} (he0 : 0 < e) (he16 : e < 16) (hd : d ≤ 3)
    {G : List T4} {C : List (List T4)} {T : List (List ℕ)}
    (h : chTFast3 B W e d G C T = true) :
    chT 8 29 28 512 B P64 Q40 W e d G C T = true := by
  unfold chTFast3 at h
  rw [bool_rec_eq] at h
  split_ifs at h with hok
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq] at h
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq] at h
  rw [fL2_eq, fL2_eq, fK8V_eq, fL2_eq, fL2_eq, bool_rec_eq] at h
  split_ifs at h with hrows
  rw [fN2_eq, fL2_eq, fL2_eq] at h
  set B2 := Nat.mul B B
  set B4 := Nat.mul B2 B2
  set B8 := Nat.mul B4 B4
  set B16 := Nat.mul B8 B8
  set R1 := Nat.mul B16 (Nat.mul B8 (Nat.mul B4 B))
  set R2 := Nat.mul R1 R1
  set R4 := Nat.mul R2 R2
  set R8 := Nat.mul R4 R4
  set R16 := Nat.mul R8 R8
  set R := B ^ 29
  have hB2 : B2 = B ^ 2 := by simp only [B2, Nat.mul_eq]; ring
  have hB4 : B4 = B ^ 4 := by simp only [B4, Nat.mul_eq, hB2]; ring
  have hB8 : B8 = B ^ 8 := by simp only [B8, Nat.mul_eq, hB4]; ring
  have hB16 : B16 = B ^ 16 := by simp only [B16, Nat.mul_eq, hB8]; ring
  have hR_eq : R1 = R := by simp only [R1, R, Nat.mul_eq, hB16, hB8, hB4]; ring
  have hR2 : R2 = R ^ 2 := by simp only [R2, Nat.mul_eq, hR_eq]; ring
  have hR4 : R4 = R ^ 4 := by simp only [R4, Nat.mul_eq, hR2]; ring
  have hR8 : R8 = R ^ 8 := by simp only [R8, Nat.mul_eq, hR4]; ring
  have hR16 : R16 = R ^ 16 := by simp only [R16, Nat.mul_eq, hR8]; ring
  have hctx : CkCtxOk ⟨B, B2, B4, B8, B16,
      Nat.sub (Nat.shiftLeft 1 64) 1, Nat.sub (Nat.shiftLeft 1 128) 1, Nat.sub (Nat.shiftLeft 1 256) 1,
      Nat.sub (Nat.shiftLeft 1 512) 1, Nat.sub (Nat.shiftLeft 1 1024) 1,
      R1, R2, R4, R8, R16,
      Nat.sub (Nat.shiftLeft 1 1856) 1, Nat.sub (Nat.shiftLeft 1 3712) 1, Nat.sub (Nat.shiftLeft 1 7424) 1,
      Nat.sub (Nat.shiftLeft 1 14848) 1, Nat.sub (Nat.shiftLeft 1 29696) 1⟩ B :=
    ⟨rfl, hB2, hB4, hB8, hB16, rfl, rfl, rfl, rfl, rfl, hR_eq, hR2, hR4, hR8, hR16, rfl, rfl, rfl, rfl, rfl⟩
  have hU0 : P512G.get 0 (P512G.mk W e 0 0) 0 = 0 := by unfold P512G.mk; rw [get_tab 0 _ (by norm_num)]; rfl
  have hUe : P512G.get 0 (P512G.mk W e 0 0) e = 0 := by
    unfold P512G.mk; rw [get_tab 0 _ he16, cond_beq, if_neg (by omega), cond_beq, if_pos rfl]
  have hmsW : msW (P512G.mk W e R B) e = [R + B, R, B, 0] := by
    unfold msW P512G.mk
    rw [get_tab 0 _ (by norm_num), get_tab 0 _ he16]
    simp only [cond_beq, ↓reduceIte, if_neg (show e ≠ 0 by omega), Nat.add_eq]
  unfold chT
  rw [fN_eq, fN_eq, fL_eq, hok]
  dsimp only [cond]
  rw [fL3_eq, fL_eq]
  have hpart1 : al (fun a => fL (rowT (cc 29 28 a) a (msW (mk W e (Nat.pow B 29) B) e) (kyU 8 29 (mk W e (Nat.pow B 29) B) (mk W e 0 0) e d G C)) fun l =>
      al (fun b => fN (Nat.mul (Nat.pow 512 (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b))) fun D => fN (P512G.get 0 l b) fun N =>
        ck2 B P64 D (Nat.pow B 29) (Nat.pow P64 29) (Nat.add a b) Q40 N (P512G.get 0 (P512G.get [] T a) b)) (cols 29 28 a)) (List.range 8) = true := by
    refine al_of_forall fun a ha => ?_
    have ha8 : a < 8 := List.mem_range.mp ha
    have hra := al_ok hrows a ha
    rw [fL2_eq, fL2_eq] at hra
    rw [fL_eq]
    refine al_of_forall fun b hb => ?_
    have hrb := al_ok hra b hb
    rw [fN2_eq, fN2_eq, fN2_eq] at hrb
    rw [fN_eq, fN_eq]
    have hcc_lt : b < cc 29 28 a := List.mem_range.mp hb
    have hcc_le : cc 29 28 a ≤ 29 ∧ a + b ≤ 28 := by
      unfold cc at hcc_lt ⊢; rw [cond_ble] at hcc_lt ⊢; simp only [Nat.sub_eq] at hcc_lt ⊢; split_ifs at hcc_lt ⊢ <;> omega
    have hrow_eq : P512G.get 0 (rowTFV (cc 29 28 a) a R B (powList2 (Nat.add (Nat.add R B) 3) 29 1) (powList2 (Nat.add B 3) 29 1) (kyU8V (mk W e R B) (mk W e 0 0) e d G C)) b =
        P512G.get 0 (rowT (cc 29 28 a) a (msW (mk W e R B) e) (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) b := by
      unfold rowTFV rowT sbL
      rw [fN2_eq, subL2_get _ _ _ hcc_lt, fL_eq, fL_eq, get_tab 0 _ hcc_lt, hmsW, Nat.sub_eq]
      have hpRB3 : ∀ k < cc 29 28 a, P512G.get 0 (powList2 (Nat.add (Nat.add R B) 3) 29 1) k = (R + B + 3) ^ k := fun k hk => by
        rw [powList2_get _ _ _ (by omega), one_mul]; rfl
      have hpB3 : ∀ k < cc 29 28 a, P512G.get 0 (powList2 (Nat.add B 3) 29 1) k = (B + 3) ^ k := fun k hk => by
        rw [powList2_get _ _ _ (by omega), one_mul]
      rw [rwSFV_get _ _ _ _ _ _ _ _ hpRB3 (by rw [powList2_len]; omega) hpB3 (by rw [powList2_len]; omega) _ _ _ _ hcc_lt]
      rw [rwSFV_get _ _ _ _ _ _ _ _ hpRB3 (by rw [powList2_len]; omega) hpB3 (by rw [powList2_len]; omega) _ _ _ _ hcc_lt]
      rw [rwS_four_eq _ _ 0 _ _ _ hcc_lt, rwS_four_eq _ _ 1 _ _ _ hcc_lt]
      have hbk : ∀ k < cc 29 28 a,
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k00 = P512G.get 0 (hA (cc 29 28 a) a 0 0 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k01 = P512G.get 0 (hA (cc 29 28 a) a 0 1 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k02 = P512G.get 0 (hA (cc 29 28 a) a 0 2 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k03 = P512G.get 0 (hA (cc 29 28 a) a 0 3 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k10 = P512G.get 0 (hA (cc 29 28 a) a 1 0 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k11 = P512G.get 0 (hA (cc 29 28 a) a 1 1 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k12 = P512G.get 0 (hA (cc 29 28 a) a 1 2 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k ∧
          bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k13 = P512G.get 0 (hA (cc 29 28 a) a 1 3 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k :=
        fun k hk => kyU8V_buckets_eq (mk W e R B) (mk W e 0 0) he16 hd hU0 hUe G C ha8 hk
      have h00 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k00 * (R + B) ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 0 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * (R + B) ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).1]
      have h01 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k01 * R ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 1 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * R ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).2.1]
      have h02 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k02 * B ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 2 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * B ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).2.2.1]
      have h10 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k10 * (R + B) ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 0 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * (R + B) ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).2.2.2.2.1]
      have h11 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k11 * R ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 1 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * R ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).2.2.2.2.2.1]
      have h12 : ∑ k ∈ range (b + 1), b.choose k * (bSum a k (kyU8V (mk W e R B) (mk W e 0 0) e d G C).k12 * B ^ (b - k)) = ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 2 (kyU 8 29 (mk W e R B) (mk W e 0 0) e d G C)) k * B ^ (b - k)) := sum_congr rfl fun k hk => by rw [(hbk k (by have := mem_range.mp hk; omega)).2.2.2.2.2.2.1]
      rw [h00, h01, h02, h10, h11, h12, (hbk b hcc_lt).2.2.2.1, (hbk b hcc_lt).2.2.2.2.2.2.2]
    have hD : 2 ^ (Nat.add (Nat.mul 9 (Nat.add a 2)) (Nat.mul 14 (Nat.add a b))) = Nat.mul (Nat.pow 512 (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b)) := by
      simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, pow_add, pow_mul, show (2 : ℕ) ^ 9 = 512 by norm_num, show (2 : ℕ) ^ 14 = 16384 by norm_num]
    have hck := dc2_5_ok hctx (by simp only [Nat.add_eq]; omega) hrb
    rw [hD, hR_eq, hrow_eq] at hck
    exact hck
  have hpart2 : al (fun s => fN (Nat.pow 16384 s) fun D => fN (Nat.pow (sm (mk W e (Nat.pow B 29) B)) s) fun N =>
      ck2 B P64 D (Nat.pow B 29) (Nat.pow P64 29) s Q40 N (P512G.get 0 (P512G.get [] T 8) s)) (List.range 29) = true := by
    refine al_of_forall fun s hs => ?_
    have hs29 : s < 29 := List.mem_range.mp hs
    have hrs := al_ok h s hs
    rw [fN_eq, fN_eq]
    have hck := dc2_5_ok hctx hs29 hrs
    have hD : 2 ^ Nat.mul 14 s = Nat.pow 16384 s := by
      simp only [Nat.mul_eq, Nat.pow_eq, pow_mul, show (2 : ℕ) ^ 14 = 16384 by norm_num]
    have hN : P512G.get 0 (powList2 (sm (mk W e R B)) 29 1) s = Nat.pow (sm (mk W e R B)) s := by
      rw [powList2_get _ _ _ hs29, one_mul]; rfl
    rw [hD, hR_eq, hN] at hck
    exact hck
  rw [hpart1, hpart2]

/-! ### Part 2: Fast FORCED unboxed V4 + A9 gTB / gTC + soundness -/

structure A9 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α
  a8 : α

def A9.get {α : Type} (v : A9 α) (i : ℕ) (z : α) : α :=
  Bool.rec (motive := fun _ => α)
    (Bool.rec (motive := fun _ => α)
      (Bool.rec (motive := fun _ => α)
        (Bool.rec (motive := fun _ => α) z v.a8 (Nat.beq i 8))
        (Bool.rec (motive := fun _ => α) v.a7 v.a6 (Nat.beq i 6))
        (Nat.ble i 7))
      (Bool.rec (motive := fun _ => α) v.a5 v.a4 (Nat.beq i 4))
      (Nat.ble i 5))
    (Bool.rec (motive := fun _ => α)
      (Bool.rec (motive := fun _ => α) v.a3 v.a2 (Nat.beq i 2))
      (Bool.rec (motive := fun _ => α) v.a1 v.a0 (Nat.beq i 0))
      (Nat.ble i 1))
    (Nat.ble i 3)

def A9.ofList {α : Type} (z : α) (l : List α) : A9 α :=
  List.rec (motive := fun _ => A9 α) ⟨z,z,z,z,z,z,z,z,z⟩ (fun x0 t1 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,z,z,z,z,z,z,z,z⟩ (fun x1 t2 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,z,z,z,z,z,z,z⟩ (fun x2 t3 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,z,z,z,z,z,z⟩ (fun x3 t4 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,x3,z,z,z,z,z⟩ (fun x4 t5 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,x3,x4,z,z,z,z⟩ (fun x5 t6 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,x3,x4,x5,z,z,z⟩ (fun x6 t7 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,x3,x4,x5,x6,z,z⟩ (fun x7 t8 _ =>
  List.rec (motive := fun _ => A9 α) ⟨x0,x1,x2,x3,x4,x5,x6,x7,z⟩ (fun x8 _ _ =>
    ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩)
  t8) t7) t6) t5) t4) t3) t2) t1) l

def fA9 {α β : Type} (f : α → (α → β) → β) (v : A9 α) (k : A9 α → β) : β :=
  A9.rec (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    f a0 fun a0 => f a1 fun a1 => f a2 fun a2 => f a3 fun a3 =>
    f a4 fun a4 => f a5 fun a5 => f a6 fun a6 => f a7 fun a7 => f a8 fun a8 =>
    k ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩) v

theorem fA9_eq {α β : Type} {f : α → (α → β) → β} (hf : ∀ x k, f x k = k x) (v : A9 α) (k : A9 α → β) :
    fA9 f v k = k v := by
  cases v; dsimp only [fA9]; simp only [hf]

abbrev T1A := A9 ℕ
abbrev T2A := A9 T1A
abbrev T3A := A9 T2A
abbrev T4A := A9 T3A

def z1A : T1A := ⟨0,0,0,0,0,0,0,0,0⟩
def z2A : T2A := ⟨z1A,z1A,z1A,z1A,z1A,z1A,z1A,z1A,z1A⟩
def z3A : T3A := ⟨z2A,z2A,z2A,z2A,z2A,z2A,z2A,z2A,z2A⟩

def packNT (NT : T4) : T4A :=
  A9.ofList z3A (mp (fun t3 => A9.ofList z2A (mp (fun t2 => A9.ofList z1A (mp (fun t1 => A9.ofList 0 t1) t2)) t3)) NT)

def fT4A {β : Type} (x : T4A) (k : T4A → β) : β :=
  fA9 (fA9 (fA9 (fA9 fN2))) x k

theorem fT4A_eq {β : Type} (x : T4A) (k : T4A → β) : fT4A x k = k x :=
  fA9_eq (fun _ _ => fA9_eq (fun _ _ => fA9_eq (fun _ _ => fA9_eq fN2_eq _ _) _ _) _ _) x k

theorem A9.get_ofList {α : Type} (z : α) (l : List α) {i : ℕ} (hi : i < 9) :
    (A9.ofList z l).get i z = P512G.get z l i := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (interval_cases i <;> rfl)

theorem get_mp_def {α β : Type} (za : α) (zb : β) (f : α → β) (hf : f za = zb) (l : List α) (i : ℕ) :
    P512G.get zb (mp f l) i = f (P512G.get za l i) := by
  by_cases hi : i < l.length
  · exact get_mp za zb f l hi
  · rw [mp_eq, get_eq, get_eq, List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by omega), hf]

structure V4 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ

def fV4 {β : Type} (v : V4) (k : V4 → β) : β :=
  V4.rec (fun a0 a1 a2 a3 => fN2 a0 fun a0 => fN2 a1 fun a1 => fN2 a2 fun a2 => fN2 a3 fun a3 => k ⟨a0,a1,a2,a3⟩) v

theorem fV4_eq {β : Type} (v : V4) (k : V4 → β) : fV4 v k = k v := by
  cases v; dsimp only [fV4]; simp only [fN2_eq]

def V4.toList (v : V4) : List ℕ := [v.v0, v.v1, v.v2, v.v3]
def V4.le (v : V4) (n : ℕ) : Prop := v.v0 ≤ n ∧ v.v1 ≤ n ∧ v.v2 ≤ n ∧ v.v3 ≤ n

def V4.ofList (l : List ℕ) : V4 :=
  ⟨P512G.get 0 l 0, P512G.get 0 l 1, P512G.get 0 l 2, P512G.get 0 l 3⟩

def V4.get4 (v : V4) (k : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) 0 v.v3 (Nat.beq k 3))
      v.v2 (Nat.beq k 2))
    (Bool.rec (motive := fun _ => ℕ) v.v1 v.v0 (Nat.beq k 0))
    (Nat.ble k 1)

def V4.st (v : V4) (k z : ℕ) : V4 :=
  Bool.rec (motive := fun _ => V4)
    (Bool.rec (motive := fun _ => V4)
      (Bool.rec (motive := fun _ => V4) v ⟨v.v0, v.v1, v.v2, z⟩ (Nat.beq k 3))
      ⟨v.v0, v.v1, z, v.v3⟩ (Nat.beq k 2))
    (Bool.rec (motive := fun _ => V4) ⟨v.v0, z, v.v2, v.v3⟩ ⟨z, v.v1, v.v2, v.v3⟩ (Nat.beq k 0))
    (Nat.ble k 1)

def V4.top (cp : V4) : V4 :=
  ⟨Nat.succ cp.v0, Nat.succ cp.v1, Nat.succ cp.v2, Nat.succ cp.v3⟩

def V4.cut (cp t : V4) (p : ℕ) : V4 :=
  ⟨Bool.rec (Nat.succ cp.v0) t.v0 (Nat.ble 1 p),
   Bool.rec (Nat.succ cp.v1) t.v1 (Nat.ble 2 p),
   Bool.rec (Nat.succ cp.v2) t.v2 (Nat.ble 3 p),
   Bool.rec (Nat.succ cp.v3) t.v3 (Nat.ble 4 p)⟩

def g4A (NT : T4A) (i j k l : ℕ) : ℕ :=
  ((NT.get i z3A).get j z2A).get k z1A |>.get l 0

def nlkA (NT : T4A) (t : V4) : ℕ :=
  g4A NT t.v0 t.v1 t.v2 t.v3

def cntP1 (T1 : T1A) (lo3 hi3 : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.sub (T1.get hi3 0) (T1.get lo3 0)) (T1.get hi3 0) (Nat.beq lo3 0)

def cntP2 (T2 : T2A) (lo2 hi2 lo3 hi3 : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Nat.sub (cntP1 (T2.get hi2 z1A) lo3 hi3) (cntP1 (T2.get lo2 z1A) lo3 hi3))
    (cntP1 (T2.get hi2 z1A) lo3 hi3) (Nat.beq lo2 0)

def cntP3 (T3 : T3A) (lo1 hi1 lo2 hi2 lo3 hi3 : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Nat.sub (cntP2 (T3.get hi1 z2A) lo2 hi2 lo3 hi3) (cntP2 (T3.get lo1 z2A) lo2 hi2 lo3 hi3))
    (cntP2 (T3.get hi1 z2A) lo2 hi2 lo3 hi3) (Nat.beq lo1 0)

def cntPA (NT : T4A) (lo hi : V4) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Nat.sub (cntP3 (NT.get hi.v0 z3A) lo.v1 hi.v1 lo.v2 hi.v2 lo.v3 hi.v3)
             (cntP3 (NT.get lo.v0 z3A) lo.v1 hi.v1 lo.v2 hi.v2 lo.v3 hi.v3))
    (cntP3 (NT.get hi.v0 z3A) lo.v1 hi.v1 lo.v2 hi.v2 lo.v3 hi.v3) (Nat.beq lo.v0 0)

def encAFast (NT : T4A) (cp top : V4) (tot : ℕ) (d n : ℕ) (t : V4) : List ℕ :=
  let t3 := NT.get t.v0 z3A
  let t2 := t3.get t.v1 z2A
  let t1 := t2.get t.v2 z1A
  let v0 := Bool.rec tot 0 (Nat.ble t.v0 cp.v0)
  let v1 := Bool.rec (((t3.get top.v1 z2A).get top.v2 z1A).get top.v3 0) 0 (Nat.ble t.v1 cp.v1)
  let v2 := Bool.rec ((t2.get top.v2 z1A).get top.v3 0) 0 (Nat.ble t.v2 cp.v2)
  let v3 := Bool.rec (t1.get top.v3 0) 0 (Nat.ble t.v3 cp.v3)
  let v4 := t1.get t.v3 0
  let u := V4.cut cp t d
  let u3 : T3A := Bool.rec (motive := fun _ => T3A) (NT.get u.v0 z3A) t3 (Nat.ble 1 d)
  let u2 : T2A := Bool.rec (motive := fun _ => T2A) (u3.get u.v1 z2A) t2 (Nat.ble 2 d)
  let u1 : T1A := Bool.rec (motive := fun _ => T1A) (u2.get u.v2 z1A) t1 (Nat.ble 3 d)
  let w0 : ℕ := Bool.rec (motive := fun _ => ℕ) tot v0 (Nat.ble 1 d)
  let w1 : ℕ := Bool.rec (motive := fun _ => ℕ) (((u3.get top.v1 z2A).get top.v2 z1A).get top.v3 0) v1 (Nat.ble 2 d)
  let w2 : ℕ := Bool.rec (motive := fun _ => ℕ) ((u2.get top.v2 z1A).get top.v3 0) v2 (Nat.ble 3 d)
  let w3 : ℕ := Bool.rec (motive := fun _ => ℕ) (u1.get top.v3 0) v3 (Nat.ble 4 d)
  let w4 := u1.get u.v3 0
  [n, v0, v1, v2, v3, v4, w0, w1, w2, w3, w4]

structure Box3 where
  t : V4
  lo : V4
  hi : V4

def bxsA (cp : V4) (b : Box3) (K : List ℕ) : List Box3 :=
  List.rec (motive := fun _ => List Box3) [b]
    (fun k _ ih => fm (fun r => tab (Nat.succ (cp.get4 k)) fun z =>
      ⟨r.t.st k z, r.lo.st k z, r.hi.st k (Nat.succ z)⟩) ih) K

def grdA (cp : V4) (As : List ℕ) : List V4 :=
  List.rec (motive := fun _ => List V4) [V4.top cp]
    (fun k _ ih => fm (fun t => tab (Nat.succ (cp.get4 k)) fun z => t.st k z) ih) As

def crnA (cp t : V4) (As : List ℕ) : ℕ → List V4 :=
  List.rec (motive := fun _ => ℕ → List V4)
    (fun s => Bool.rec [] [V4.top cp] (Nat.beq s 0))
    (fun k _ ih s => app (mp (fun u => u.st k (Nat.succ (t.get4 k))) (ih s))
                         (mp (fun u => u.st k (t.get4 k)) (ih (Nat.sub 1 s)))) As

def sumCrn3 (lo3 hi3 : ℕ) (cs : List (ℕ × T1A)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Prod.rec (fun w t1 =>
      Bool.rec (ih (Nat.add acc (Nat.mul w (cntP1 t1 lo3 hi3)))) (ih acc) (Nat.beq w 0)) p) cs 0

def sumCrn2 (lo2 hi2 lo3 hi3 : ℕ) (cs : List (ℕ × T2A)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Prod.rec (fun w t2 =>
      Bool.rec (ih (Nat.add acc (Nat.mul w (cntP2 t2 lo2 hi2 lo3 hi3)))) (ih acc) (Nat.beq w 0)) p) cs 0

def sumCrn1 (lo1 hi1 lo2 hi2 lo3 hi3 : ℕ) (cs : List (ℕ × T3A)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Prod.rec (fun w t3 =>
      Bool.rec (ih (Nat.add acc (Nat.mul w (cntP3 t3 lo1 hi1 lo2 hi2 lo3 hi3)))) (ih acc) (Nat.beq w 0)) p) cs 0

def gBA (NT : T4A) (cp top : V4) (tot d : ℕ) (As K : List ℕ) : List (List ℕ) :=
  Bool.rec (motive := fun _ => List (List ℕ))
    (Bool.rec (motive := fun _ => List (List ℕ))
      (Bool.rec (motive := fun _ => List (List ℕ))
        (List.rec (motive := fun _ => List (List ℕ)) []
          (fun t _ ihT =>
            let c0 := mp (fun u => let t1 := ((NT.get u.v0 z3A).get u.v1 z2A).get u.v2 z1A; (t1.get u.v3 0, t1)) (crnA cp t As 0)
            let c1 := mp (fun u => let t1 := ((NT.get u.v0 z3A).get u.v1 z2A).get u.v2 z1A; (t1.get u.v3 0, t1)) (crnA cp t As 1)
            List.rec (motive := fun _ => List (List ℕ)) ihT
              (fun r _ ihB =>
                fN2 (Nat.sub (sumCrn3 r.lo.v3 r.hi.v3 c0) (sumCrn3 r.lo.v3 r.hi.v3 c1)) fun n =>
                Bool.rec (encAFast NT cp top tot 3 n r.t :: ihB) ihB (Nat.beq n 0))
              (bxsA cp ⟨t, ⟨0,0,0,0⟩, top⟩ K))
          (grdA cp As))
        (List.rec (motive := fun _ => List (List ℕ)) []
          (fun t _ ihT =>
            let c0 := mp (fun u => let t2 := (NT.get u.v0 z3A).get u.v1 z2A; ((t2.get u.v2 z1A).get u.v3 0, t2)) (crnA cp t As 0)
            let c1 := mp (fun u => let t2 := (NT.get u.v0 z3A).get u.v1 z2A; ((t2.get u.v2 z1A).get u.v3 0, t2)) (crnA cp t As 1)
            List.rec (motive := fun _ => List (List ℕ)) ihT
              (fun r _ ihB =>
                fN2 (Nat.sub (sumCrn2 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 c0) (sumCrn2 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 c1)) fun n =>
                Bool.rec (encAFast NT cp top tot 2 n r.t :: ihB) ihB (Nat.beq n 0))
              (bxsA cp ⟨t, ⟨0,0,0,0⟩, top⟩ K))
          (grdA cp As))
        (Nat.beq d 2))
      (List.rec (motive := fun _ => List (List ℕ)) []
        (fun t _ ihT =>
          let c0 := mp (fun u => let t3 := NT.get u.v0 z3A; (((t3.get u.v1 z2A).get u.v2 z1A).get u.v3 0, t3)) (crnA cp t As 0)
          let c1 := mp (fun u => let t3 := NT.get u.v0 z3A; (((t3.get u.v1 z2A).get u.v2 z1A).get u.v3 0, t3)) (crnA cp t As 1)
          List.rec (motive := fun _ => List (List ℕ)) ihT
            (fun r _ ihB =>
              fN2 (Nat.sub (sumCrn1 r.lo.v1 r.hi.v1 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 c0) (sumCrn1 r.lo.v1 r.hi.v1 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 c1)) fun n =>
              Bool.rec (encAFast NT cp top tot 1 n r.t :: ihB) ihB (Nat.beq n 0))
            (bxsA cp ⟨t, ⟨0,0,0,0⟩, top⟩ K))
        (grdA cp As))
      (Nat.beq d 1))
    (List.rec (motive := fun _ => List (List ℕ)) []
      (fun r _ ihB =>
        fN2 (Nat.mul tot (cntPA NT r.lo r.hi)) fun n =>
        Bool.rec (encAFast NT cp top tot 0 n r.t :: ihB) ihB (Nat.beq n 0))
      (bxsA cp ⟨top, ⟨0,0,0,0⟩, top⟩ K))
    (Nat.beq d 0)

def gAsA (NT : T4A) (cp top : V4) (tot d : ℕ) (As : List ℕ) : T4 :=
  [mp (gBA NT cp top tot d As) (sbs (lvs d)), mp (fun K => gBA NT cp top tot d As (d :: K)) (sbs (lvs d))]

def gTBA (NT : T4) (cp : List ℕ) (d : ℕ) : List T4 :=
  fT4A (packNT NT) fun NT9 =>
  fV4 (V4.ofList cp) fun cp4 =>
  fV4 (V4.top cp4) fun top =>
  fN2 (nlkA NT9 top) fun tot =>
  mp (gAsA NT9 cp4 top tot d) (sbs (List.range d))

def clsA (cp : V4) (As : List ℕ) : ℕ → List (V4 × V4) :=
  List.rec (motive := fun _ => ℕ → List (V4 × V4))
    (fun s => Bool.rec [] [(V4.top cp, V4.top cp)] (Nat.beq s 0))
    (fun k _ ih s =>
      app (fm (fun r => tab (Nat.succ (cp.get4 k)) fun z => (r.1.st k z, r.2.st k (Nat.succ z))) (ih s))
          (fm (fun r => tab (Nat.succ (cp.get4 k)) fun z => (r.1.st k z, r.2.st k z)) (ih (Nat.sub 1 s)))) As

def gXA (NT : T4A) (cp top : V4) (tot d : ℕ) (K : List ℕ) (t u : V4) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) []
    (fun r _ ih =>
      fN2 (cntPA NT r.lo r.hi) fun n =>
      Bool.rec (encAFast NT cp top tot d n r.t :: ih) ih (Nat.beq n 0))
    (bxsA cp ⟨t, ⟨0,0,0,0⟩, u⟩ K)

def gClA (NT : T4A) (cp top : V4) (tot d : ℕ) (l : List (V4 × V4)) : T4 :=
  List.rec (motive := fun _ => T4) []
    (fun r _ ih =>
      Bool.rec
        ((mp (fun K => Bool.rec (gXA NT cp top tot d K r.1 r.2) [] (emp K)) (sbs (lvs d))) :: ih)
        ih (Nat.beq (nlkA NT r.2) 0)) l

def gCsA (NT : T4A) (cp top : V4) (tot d : ℕ) (As : List ℕ) : List T4 :=
  [gClA NT cp top tot d (clsA cp As 0), gClA NT cp top tot d (clsA cp As 1)]

def gTCA (NT : T4) (cp : List ℕ) (d : ℕ) : List (List T4) :=
  fT4A (packNT NT) fun NT9 =>
  fV4 (V4.ofList cp) fun cp4 =>
  fV4 (V4.top cp4) fun top =>
  fN2 (nlkA NT9 top) fun tot =>
  mp (gCsA NT9 cp4 top tot d) (sbs (List.range d))

/-! ### Soundness proofs for `gTBA = gTB` and `gTCA = gTC` -/

theorem g4A_packNT (NT : T4) {i j k l : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9) (hl : l < 9) :
    g4A (packNT NT) i j k l = g4 NT i j k l := by
  unfold g4A packNT g4
  rw [A9.get_ofList _ _ hi, get_mp_def [] z3A _ rfl NT i]
  rw [A9.get_ofList _ _ hj, get_mp_def [] z2A _ rfl _ j]
  rw [A9.get_ofList _ _ hk, get_mp_def [] z1A _ rfl _ k]
  rw [A9.get_ofList _ _ hl]

theorem nlkA_packNT (NT : T4) {v : V4} (hv : v.le 8) :
    nlkA (packNT NT) v = nlk NT v.toList := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  unfold nlkA nlk V4.toList
  exact g4A_packNT NT (by omega : v.v0 < 9) (by omega) (by omega) (by omega)

theorem V4.get4_ofList (cp : List ℕ) {k : ℕ} (hk : k < 4) :
    (V4.ofList cp).get4 k = P512G.get 0 cp k := by
  interval_cases k <;> rfl

theorem V4.get4_eq_get (v : V4) {k : ℕ} (hk : k < 4) :
    v.get4 k = P512G.get 0 v.toList k := by
  interval_cases k <;> rfl

theorem V4.st_toList (v : V4) {k : ℕ} (hk : k < 4) (z : ℕ) :
    (v.st k z).toList = P512G.st v.toList k z := by
  interval_cases k <;> rfl

theorem V4.st_le {v : V4} {n k z : ℕ} (hv : v.le n) (hz : z ≤ n) :
    (v.st k z).le n := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  unfold V4.st V4.le
  simp only [bool_rec_ble, bool_rec_beq]
  split_ifs <;> exact ⟨by omega, by omega, by omega, by omega⟩

theorem V4.top_toList (cp : List ℕ) :
    (V4.top (V4.ofList cp)).toList = topL cp := rfl

theorem V4.top_le {cp : V4} {n : ℕ} (h : cp.le n) : (V4.top cp).le (n + 1) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  dsimp only [V4.top, V4.le]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem V4.cut_toList (cp : List ℕ) (t : V4) {p : ℕ} (hp : p ≤ 4) :
    (V4.cut (V4.ofList cp) t p).toList = cutL cp t.toList p := by
  interval_cases p <;> rfl

theorem cntP1_eq (NT : T4) {i j k lo3 hi3 : ℕ}
    (hi : i < 9) (hj : j < 9) (hk : k < 9) (hlo3 : lo3 < 9) (hhi3 : hi3 < 9) :
    cntP1 ((((packNT NT).get i z3A).get j z2A).get k z1A) lo3 hi3 =
    dif lo3 hi3 fun l => g4 NT i j k l := by
  unfold cntP1 dif
  rw [bool_rec_beq, cond_beq]
  have h1 := g4A_packNT NT hi hj hk hhi3
  have h2 := g4A_packNT NT hi hj hk hlo3
  unfold g4A at h1 h2
  rw [h1, h2]

theorem cntP2_eq (NT : T4) {i j lo2 hi2 lo3 hi3 : ℕ}
    (hi : i < 9) (hj : j < 9) (hlo2 : lo2 < 9) (hhi2 : hi2 < 9) (hlo3 : lo3 < 9) (hhi3 : hi3 < 9) :
    cntP2 (((packNT NT).get i z3A).get j z2A) lo2 hi2 lo3 hi3 =
    dif lo2 hi2 fun k => dif lo3 hi3 fun l => g4 NT i j k l := by
  unfold cntP2 dif
  rw [bool_rec_beq, cond_beq]
  rw [cntP1_eq NT hi hj hhi2 hlo3 hhi3, cntP1_eq NT hi hj hlo2 hlo3 hhi3]; rfl

theorem cntP3_eq (NT : T4) {i lo1 hi1 lo2 hi2 lo3 hi3 : ℕ}
    (hi : i < 9) (hlo1 : lo1 < 9) (hhi1 : hi1 < 9) (hlo2 : lo2 < 9) (hhi2 : hi2 < 9) (hlo3 : lo3 < 9) (hhi3 : hi3 < 9) :
    cntP3 ((packNT NT).get i z3A) lo1 hi1 lo2 hi2 lo3 hi3 =
    dif lo1 hi1 fun j => dif lo2 hi2 fun k => dif lo3 hi3 fun l => g4 NT i j k l := by
  unfold cntP3 dif
  rw [bool_rec_beq, cond_beq]
  rw [cntP2_eq NT hi hhi1 hlo2 hhi2 hlo3 hhi3, cntP2_eq NT hi hlo1 hlo2 hhi2 hlo3 hhi3]; rfl

theorem cntPA_eq (NT : T4) {lo hi : V4} (hlo : lo.le 8) (hhi : hi.le 8) :
    cntPA (packNT NT) lo hi = cntP NT lo.toList hi.toList := by
  rcases hlo with ⟨l0, l1, l2, l3⟩
  rcases hhi with ⟨h0, h1, h2, h3⟩
  unfold cntPA cntP dif V4.toList
  rw [bool_rec_beq, cond_beq]
  rw [cntP3_eq NT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      cntP3_eq NT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl

theorem encAFast_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7)
    {d : ℕ} (hd : d ≤ 3) (n : ℕ) {t : V4} (ht : t.le 8) :
    encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp))
      (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n t = enc NT cp d n t.toList := by
  have htop : (V4.top (V4.ofList cp)).le 8 := V4.top_le hcp
  have hc0 : (V4.ofList cp).v0 ≤ 7 := hcp.1
  have hc1 : (V4.ofList cp).v1 ≤ 7 := hcp.2.1
  have hc2 : (V4.ofList cp).v2 ≤ 7 := hcp.2.2.1
  have hc3 : (V4.ofList cp).v3 ≤ 7 := hcp.2.2.2
  have ht0 : t.v0 ≤ 8 := ht.1
  have ht1 : t.v1 ≤ 8 := ht.2.1
  have ht2 : t.v2 ≤ 8 := ht.2.2.1
  have ht3 : t.v3 ≤ 8 := ht.2.2.2
  unfold encAFast enc tab
  rw [fL_eq, mp_eq, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.map_cons, List.map_nil]
  have hnv : ∀ (v : V4),
      nvP NT cp v.toList 0 = (if v.v0 ≤ (V4.ofList cp).v0 then 0 else g4 NT ((V4.ofList cp).v0 + 1) ((V4.ofList cp).v1 + 1) ((V4.ofList cp).v2 + 1) ((V4.ofList cp).v3 + 1)) ∧
      nvP NT cp v.toList 1 = (if v.v1 ≤ (V4.ofList cp).v1 then 0 else g4 NT v.v0 ((V4.ofList cp).v1 + 1) ((V4.ofList cp).v2 + 1) ((V4.ofList cp).v3 + 1)) ∧
      nvP NT cp v.toList 2 = (if v.v2 ≤ (V4.ofList cp).v2 then 0 else g4 NT v.v0 v.v1 ((V4.ofList cp).v2 + 1) ((V4.ofList cp).v3 + 1)) ∧
      nvP NT cp v.toList 3 = (if v.v3 ≤ (V4.ofList cp).v3 then 0 else g4 NT v.v0 v.v1 v.v2 ((V4.ofList cp).v3 + 1)) ∧
      nvP NT cp v.toList 4 = g4 NT v.v0 v.v1 v.v2 v.v3 := by
    intro v
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · unfold nvP; change cond (Nat.ble v.v0 (P512G.get 0 cp 0)) 0 _ = _; rw [cond_ble, fL_eq]; rfl
    · unfold nvP; change cond (Nat.ble v.v1 (P512G.get 0 cp 1)) 0 _ = _; rw [cond_ble, fL_eq]; rfl
    · unfold nvP; change cond (Nat.ble v.v2 (P512G.get 0 cp 2)) 0 _ = _; rw [cond_ble, fL_eq]; rfl
    · unfold nvP; change cond (Nat.ble v.v3 (P512G.get 0 cp 3)) 0 _ = _; rw [cond_ble, fL_eq]; rfl
  have hnt := hnv t
  have hnu := hnv (V4.cut (V4.ofList cp) t d)
  rw [← V4.cut_toList cp t (by omega : d ≤ 4)]
  change _ = [n, nvP NT cp t.toList 0, nvP NT cp t.toList 1, nvP NT cp t.toList 2, nvP NT cp t.toList 3, nvP NT cp t.toList 4,
    nvP NT cp (V4.cut (V4.ofList cp) t d).toList 0, nvP NT cp (V4.cut (V4.ofList cp) t d).toList 1,
    nvP NT cp (V4.cut (V4.ofList cp) t d).toList 2, nvP NT cp (V4.cut (V4.ofList cp) t d).toList 3,
    nvP NT cp (V4.cut (V4.ofList cp) t d).toList 4]
  rw [hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2.1, hnt.2.2.2.2,
      hnu.1, hnu.2.1, hnu.2.2.1, hnu.2.2.2.1, hnu.2.2.2.2]
  have hg := fun {a b c e : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9) (he : e < 9) =>
    g4A_packNT NT ha hb hc he
  unfold g4A at hg
  interval_cases d <;> (
    dsimp only [V4.cut, V4.top, nlkA, g4A, Nat.ble, Bool.rec]
    simp only [bool_rec_ble, Nat.not_succ_le_self, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (apply hg <;> omega) | (congr 1; apply hg <;> omega))

theorem bxsA_eq (cp : List ℕ) (hcp : (V4.ofList cp).le 7) (b : Box3)
    (hb : b.t.le 8 ∧ b.lo.le 8 ∧ b.hi.le 8) (K : List ℕ) (hK : ∀ k ∈ K, k < 4) :
    (bxsA (V4.ofList cp) b K).map (fun r => [r.t.toList, r.lo.toList, r.hi.toList]) =
      bxs cp [b.t.toList, b.lo.toList, b.hi.toList] K ∧
    ∀ r ∈ bxsA (V4.ofList cp) b K, r.t.le 8 ∧ r.lo.le 8 ∧ r.hi.le 8 := by
  induction K with
  | nil => exact ⟨rfl, fun r hr => by simp [bxsA] at hr; subst hr; exact hb⟩
  | cons k ks ih =>
    have hk4 : k < 4 := hK k List.mem_cons_self
    have hks : ∀ x ∈ ks, x < 4 := fun x hx => hK x (List.mem_cons_of_mem _ hx)
    obtain ⟨heq, hle⟩ := ih hks
    have hstep1 : bxsA (V4.ofList cp) b (k :: ks) =
        (bxsA (V4.ofList cp) b ks).flatMap (fun r => (List.range (Nat.succ ((V4.ofList cp).get4 k))).map fun z =>
          ⟨r.t.st k z, r.lo.st k z, r.hi.st k (Nat.succ z)⟩) := by
      change fm _ _ = _; rw [fm_eq]; refine List.flatMap_congr fun r _ => ?_; unfold tab; rw [mp_eq]
    have hstep2 : bxs cp [b.t.toList, b.lo.toList, b.hi.toList] (k :: ks) =
        (bxs cp [b.t.toList, b.lo.toList, b.hi.toList] ks).flatMap (fun r => (List.range (Nat.succ (P512G.get 0 cp k))).map fun z =>
          [st (P512G.get [] r 0) k z, st (P512G.get [] r 1) k z, st (P512G.get [] r 2) k (Nat.succ z)]) := by
      change fm _ _ = _; rw [fm_eq]; refine List.flatMap_congr fun r _ => ?_; unfold tab; rw [mp_eq]
    rw [hstep1, hstep2]
    refine ⟨?_, ?_⟩
    · rw [List.map_flatMap, ← heq, List.flatMap_map]
      refine List.flatMap_congr fun r _ => ?_
      rw [List.map_map, V4.get4_ofList cp hk4]
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_def]
      rw [V4.st_toList _ hk4, V4.st_toList _ hk4, V4.st_toList _ hk4]; rfl
    · intro r' hr'
      rw [List.mem_flatMap] at hr'
      obtain ⟨r, hr, hr'⟩ := hr'
      rw [List.mem_map] at hr'
      obtain ⟨z, hz, rfl⟩ := hr'
      have hz' := List.mem_range.mp hz
      have hck : (V4.ofList cp).get4 k ≤ 7 := by
        interval_cases k
        · exact hcp.1
        · exact hcp.2.1
        · exact hcp.2.2.1
        · exact hcp.2.2.2
      obtain ⟨ht, hlo, hhi⟩ := hle r hr
      exact ⟨V4.st_le ht (by omega), V4.st_le hlo (by omega), V4.st_le hhi (by omega)⟩

theorem bxsA_lo_zero (cp : V4) (b : Box3) (d : ℕ) (K : List ℕ) (hK : ∀ k ∈ K, d ≤ k)
    (h0 : (1 ≤ d → b.lo.v0 = 0) ∧ (2 ≤ d → b.lo.v1 = 0) ∧ (3 ≤ d → b.lo.v2 = 0)) :
    ∀ r ∈ bxsA cp b K, (1 ≤ d → r.lo.v0 = 0) ∧ (2 ≤ d → r.lo.v1 = 0) ∧ (3 ≤ d → r.lo.v2 = 0) := by
  induction K with
  | nil => intro r hr; simp [bxsA] at hr; subst hr; exact h0
  | cons k ks ih =>
    have hkd : d ≤ k := hK k List.mem_cons_self
    have hks := ih fun x hx => hK x (List.mem_cons_of_mem _ hx)
    intro r' hr'
    change r' ∈ fm _ _ at hr'
    rw [fm_eq, List.mem_flatMap] at hr'
    obtain ⟨r, hr, hr'⟩ := hr'
    unfold tab at hr'; rw [mp_eq, List.mem_map] at hr'
    obtain ⟨z, _, rfl⟩ := hr'
    obtain ⟨h1, h2, h3⟩ := hks r hr
    unfold V4.st
    simp only [bool_rec_ble, bool_rec_beq]
    split_ifs <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> try omega
    all_goals first | exact h1 h | exact h2 h | exact h3 h

theorem grdA_eq (cp : List ℕ) (hcp : (V4.ofList cp).le 7) (As : List ℕ) (hAs : ∀ k ∈ As, k < 4) :
    (grdA (V4.ofList cp) As).map V4.toList = grd cp As ∧
    ∀ t ∈ grdA (V4.ofList cp) As, t.le 8 ∧ ∀ k ∈ As, t.get4 k ≤ (V4.ofList cp).get4 k := by
  induction As with
  | nil =>
    refine ⟨rfl, fun t ht => ?_⟩
    simp [grdA] at ht; subst ht
    exact ⟨V4.top_le hcp, fun k hk => nomatch hk⟩
  | cons k ks ih =>
    have hk4 : k < 4 := hAs k List.mem_cons_self
    obtain ⟨heq, hle⟩ := ih fun x hx => hAs x (List.mem_cons_of_mem _ hx)
    have h1 : grdA (V4.ofList cp) (k :: ks) = (grdA (V4.ofList cp) ks).flatMap fun t =>
        (List.range (Nat.succ ((V4.ofList cp).get4 k))).map fun z => t.st k z := by
      change fm _ _ = _; rw [fm_eq]; refine List.flatMap_congr fun _ _ => ?_; unfold tab; rw [mp_eq]
    have h2 : grd cp (k :: ks) = (grd cp ks).flatMap fun t =>
        (List.range (Nat.succ (P512G.get 0 cp k))).map fun z => st t k z := by
      change fm _ _ = _; rw [fm_eq]; refine List.flatMap_congr fun _ _ => ?_; unfold tab; rw [mp_eq]
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [List.map_flatMap, ← heq, List.flatMap_map]
      refine List.flatMap_congr fun t _ => ?_
      rw [List.map_map, V4.get4_ofList cp hk4]
      exact List.map_congr_left fun z _ => V4.st_toList t hk4 z
    · intro t' ht'
      rw [List.mem_flatMap] at ht'
      obtain ⟨t, ht, ht'⟩ := ht'
      rw [List.mem_map] at ht'
      obtain ⟨z, hz, rfl⟩ := ht'
      have hz' := List.mem_range.mp hz
      have hck : (V4.ofList cp).get4 k ≤ 7 := by
        interval_cases k
        · exact hcp.1
        · exact hcp.2.1
        · exact hcp.2.2.1
        · exact hcp.2.2.2
      obtain ⟨htle, htk⟩ := hle t ht
      refine ⟨V4.st_le htle (by omega), fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · have : (t.st j z).get4 j = z := by interval_cases j <;> rfl
        rw [this]; omega
      · by_cases hjk : j = k
        · subst hjk; have : (t.st j z).get4 j = z := by interval_cases j <;> rfl
          rw [this]; omega
        · have hj4 : j < 4 := hAs j (List.mem_cons_of_mem _ hj)
          have : (t.st k z).get4 j = t.get4 j := by interval_cases k <;> interval_cases j <;> first | exact absurd rfl hjk | rfl
          rw [this]; exact htk j hj

theorem crnA_eq (cp : List ℕ) (hcp : (V4.ofList cp).le 7) (t : V4) (As : List ℕ)
    (hAs : ∀ k ∈ As, k < 4) (htk : ∀ k ∈ As, t.get4 k ≤ (V4.ofList cp).get4 k) (s : ℕ) :
    (crnA (V4.ofList cp) t As s).map V4.toList = crn cp t.toList As s ∧
    ∀ u ∈ crnA (V4.ofList cp) t As s, u.le 8 := by
  induction As generalizing s with
  | nil =>
    unfold crnA crn; simp only [bool_rec_beq, cond_beq]
    split_ifs
    · exact ⟨rfl, fun u hu => by simp at hu; subst hu; exact V4.top_le hcp⟩
    · exact ⟨rfl, fun u hu => nomatch hu⟩
  | cons k ks ih =>
    have hk4 : k < 4 := hAs k List.mem_cons_self
    have hks : ∀ x ∈ ks, x < 4 := fun x hx => hAs x (List.mem_cons_of_mem _ hx)
    have htk' : ∀ x ∈ ks, t.get4 x ≤ (V4.ofList cp).get4 x := fun x hx => htk x (List.mem_cons_of_mem _ hx)
    obtain ⟨heq1, hle1⟩ := ih hks htk' s
    obtain ⟨heq2, hle2⟩ := ih hks htk' (Nat.sub 1 s)
    have hstep1 : crnA (V4.ofList cp) t (k :: ks) s =
        (crnA (V4.ofList cp) t ks s).map (fun u => u.st k (Nat.succ (t.get4 k))) ++
        (crnA (V4.ofList cp) t ks (Nat.sub 1 s)).map (fun u => u.st k (t.get4 k)) := by
      change app (mp _ _) (mp _ _) = _; rw [app_eq, mp_eq, mp_eq]; rfl
    have hstep2 : crn cp t.toList (k :: ks) s =
        (crn cp t.toList ks s).map (fun u => st u k (Nat.succ (P512G.get 0 t.toList k))) ++
        (crn cp t.toList ks (Nat.sub 1 s)).map (fun u => st u k (P512G.get 0 t.toList k)) := by
      change app (mp _ _) (mp _ _) = _; rw [app_eq, mp_eq, mp_eq]; rfl
    rw [hstep1, hstep2]
    have hck : (V4.ofList cp).get4 k ≤ 7 := by
      interval_cases k
      · exact hcp.1
      · exact hcp.2.1
      · exact hcp.2.2.1
      · exact hcp.2.2.2
    have htk0 : t.get4 k ≤ 7 := le_trans (htk k List.mem_cons_self) hck
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_map, List.map_map, ← heq1, ← heq2, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun u _ => ?_
        simp only [Function.comp_def]; rw [V4.st_toList u hk4, V4.get4_eq_get t hk4]
      · refine List.map_congr_left fun u _ => ?_
        simp only [Function.comp_def]; rw [V4.st_toList u hk4, V4.get4_eq_get t hk4]
    · intro u' hu'
      rw [List.mem_append, List.mem_map, List.mem_map] at hu'
      rcases hu' with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact V4.st_le (hle1 u hu) (by omega)
      · exact V4.st_le (hle2 u hu) (by omega)

theorem sumCrn_gen {α : Type} (f : α → ℕ) (cs : List (ℕ × α)) (acc : ℕ) :
    List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
      (fun p _ ih acc => Prod.rec (fun w x =>
        Bool.rec (ih (Nat.add acc (Nat.mul w (f x)))) (ih acc) (Nat.beq w 0)) p) cs acc =
    acc + (cs.map fun p => p.1 * f p.2).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨w, x⟩
    change Bool.rec (motive := fun _ => ℕ) _ _ (Nat.beq w 0) = _
    rw [bool_rec_beq]
    split_ifs with hw
    · rw [ih, hw]; simp
    · rw [ih]; simp [Nat.add_eq, Nat.mul_eq, Nat.add_assoc]

theorem flt_append {α : Type} (N : α → ℕ) (f : α → ℕ → List ℕ) (l1 l2 : List α) :
    flt N f (l1 ++ l2) = flt N f l1 ++ flt N f l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    have h1 : flt N f (x :: (xs ++ l2)) = if N x = 0 then flt N f (xs ++ l2) else f x (N x) :: flt N f (xs ++ l2) :=
      (fN_eq _ _).trans (cond_beq _ _ _ _)
    have h2 : flt N f (x :: xs) = if N x = 0 then flt N f xs else f x (N x) :: flt N f xs :=
      (fN_eq _ _).trans (cond_beq _ _ _ _)
    rw [List.cons_append, h1, h2, ih]
    split_ifs <;> rfl

theorem list_rec_flt {α : Type} (N : α → ℕ) (f : α → ℕ → List ℕ) (l : List α) (base : List (List ℕ)) :
    List.rec (motive := fun _ => List (List ℕ)) base
      (fun r _ ih => fN2 (N r) fun n => Bool.rec (f r n :: ih) ih (Nat.beq n 0)) l =
    flt N f l ++ base := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    have h1 : flt N f (r :: rs) = if N r = 0 then flt N f rs else f r (N r) :: flt N f rs :=
      (fN_eq _ _).trans (cond_beq _ _ _ _)
    change fN2 (N r) (fun n => Bool.rec (motive := fun _ => List (List ℕ)) (f r n :: _) _ (Nat.beq n 0)) = _
    rw [fN2_eq, bool_rec_beq, h1, ih]
    split_ifs <;> rfl

theorem gBA_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7)
    {d : ℕ} (hd : d ≤ 3) (As K : List ℕ)
    (hAs : ∀ k ∈ As, k < d) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) :
    gBA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp))
      (nlkA (packNT NT) (V4.top (V4.ofList cp))) d As K = gB NT cp d As K := by
  have hAs4 : ∀ k ∈ As, k < 4 := fun k hk => by have := hAs k hk; omega
  have hK4 : ∀ k ∈ K, k < 4 := fun k hk => (hK k hk).2
  have hKd : ∀ k ∈ K, d ≤ k := fun k hk => (hK k hk).1
  have htop_le : (V4.top (V4.ofList cp)).le 8 := V4.top_le hcp
  have h0le : (⟨0,0,0,0⟩ : V4).le 8 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hfl_itB : ∀ (ts : List V4) (hts : ∀ t ∈ ts, t.le 8 ∧ ∀ k ∈ As, t.get4 k ≤ (V4.ofList cp).get4 k)
      (Nfast : V4 → Box3 → ℕ)
      (hN : ∀ t ∈ ts, ∀ r ∈ bxsA (V4.ofList cp) ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ K,
        Nfast t r = Nat.sub (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 0)
                            (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1)),
      List.rec (motive := fun _ => List (List ℕ)) []
        (fun t _ ihT =>
          List.rec (motive := fun _ => List (List ℕ)) ihT
            (fun r _ ihB =>
              fN2 (Nfast t r) fun n =>
              Bool.rec (encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n r.t :: ihB) ihB (Nat.beq n 0))
            (bxsA (V4.ofList cp) ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ K)) ts =
      flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1))
          (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
          ((ts.map V4.toList).flatMap fun t => (bxs cp [t, [0, 0, 0, 0], topL cp] K).map fun r => [P512G.get [] r 0, P512G.get [] r 1, P512G.get [] r 2, t]) := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro hts Nfast hN
      have ht_le := (hts t List.mem_cons_self).1
      have hih := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) Nfast (fun x hx => hN x (List.mem_cons_of_mem _ hx))
      change List.rec (motive := fun _ => List (List ℕ)) _ _ (bxsA _ _ _) = _
      rw [list_rec_flt, hih, List.map_cons, List.flatMap_cons, flt_append]
      congr 1
      obtain ⟨hbxs_eq, hbxs_le⟩ := bxsA_eq cp hcp ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ ⟨ht_le, h0le, htop_le⟩ K hK4
      change _ = bxs cp [t.toList, [0, 0, 0, 0], topL cp] K at hbxs_eq
      rw [← hbxs_eq, List.map_map]
      have hflt_map : ∀ (bs : List Box3)
          (hbs : ∀ r ∈ bs, r.t.le 8 ∧ Nfast t r = Nat.sub (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 0)
                                                          (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1)),
          flt (Nfast t) (fun r n => encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n r.t) bs =
          flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1))
              (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
              (bs.map (fun r => [r.t.toList, r.lo.toList, r.hi.toList, t.toList])) := by
        intro bs
        induction bs with
        | nil => intros; rfl
        | cons r rs ihr =>
          intro hbs
          obtain ⟨hrt, hnr⟩ := hbs r List.mem_cons_self
          have ihr' := ihr fun x hx => hbs x (List.mem_cons_of_mem _ hx)
          have h1 : flt (Nfast t) (fun r n => encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n r.t) (r :: rs) =
              if Nfast t r = 0 then flt _ _ rs else encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d (Nfast t r) r.t :: flt _ _ rs :=
            (fN_eq _ _).trans (cond_beq _ _ _ _)
          have h2 : flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1))
              (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
              ([r.t.toList, r.lo.toList, r.hi.toList, t.toList] :: rs.map (fun r => [r.t.toList, r.lo.toList, r.hi.toList, t.toList])) =
              if Nat.sub (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 0) (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1) = 0
              then flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1))
                (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
                (rs.map (fun r => [r.t.toList, r.lo.toList, r.hi.toList, t.toList]))
              else enc NT cp d (Nat.sub (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 0) (prs NT cp d As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1)) r.t.toList ::
                flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1))
                  (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
                  (rs.map (fun r => [r.t.toList, r.lo.toList, r.hi.toList, t.toList])) := by
            refine (fN_eq _ _).trans ((cond_beq _ _ _ _).trans ?_)
            split_ifs
            · rfl
            · dsimp only; rw [fL_eq]; rfl
          rw [List.map_cons, h1, h2, hnr, ihr', encAFast_eq NT cp hcp hd _ hrt]
      exact hflt_map _ fun r hr => ⟨(hbxs_le r hr).1, hN t List.mem_cons_self r hr⟩
  have hitB_eq : itB cp As K = (grd cp As).flatMap fun t => (bxs cp [t, [0, 0, 0, 0], topL cp] K).map fun r => [P512G.get [] r 0, P512G.get [] r 1, P512G.get [] r 2, t] := by
    unfold itB; rw [fm_eq]; refine List.flatMap_congr fun _ _ => mp_eq _ _
  obtain ⟨hgrd_eq, hgrd_le⟩ := grdA_eq cp hcp As hAs4
  unfold gB; rw [hitB_eq, ← hgrd_eq]
  unfold gBA
  interval_cases d
  · -- d = 0
    have hAs0 : As = [] := by cases As with | nil => rfl | cons k _ => exact absurd (hAs k List.mem_cons_self) (by omega)
    subst hAs0
    dsimp only [Nat.beq, Bool.rec, grdA]
    have h1 := hfl_itB [V4.top (V4.ofList cp)]
      (fun t ht => by simp at ht; subst ht; exact ⟨htop_le, fun k hk => nomatch hk⟩)
      (fun _ r => Nat.mul (nlkA (packNT NT) (V4.top (V4.ofList cp))) (cntPA (packNT NT) r.lo r.hi))
      (fun t ht r hr => by
        simp at ht; subst ht
        have hrle := (bxsA_eq cp hcp ⟨V4.top (V4.ofList cp), ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ ⟨htop_le, h0le, htop_le⟩ K hK4).2 r hr
        unfold prs crn hiD
        simp only [fL_eq, cond_beq, ↓reduceIte, an_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
        have hhi0 : tab 4 (fun k => cond (Nat.ble (Nat.succ k) 0) (P512G.get 0 (topL cp) k) (P512G.get 0 (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, (V4.ofList cp).top.toList] 2) k)) = r.hi.toList := rfl
        rw [hhi0, nlkA_packNT NT htop_le, cntPA_eq NT hrle.2.1 hrle.2.2, V4.top_toList]; dsimp only [P512G.get]; simp [Nat.mul_eq])
    simpa [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h1
  · -- d = 1
    dsimp only [Nat.beq, Bool.rec]
    refine hfl_itB _ hgrd_le _ fun t ht r hr => ?_
    obtain ⟨ht_le, htk⟩ := hgrd_le t ht
    obtain ⟨_, hrlo, hrhi⟩ := (bxsA_eq cp hcp ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ ⟨ht_le, h0le, htop_le⟩ K hK4).2 r hr
    rcases hrlo with ⟨l0, l1, l2, l3⟩
    rcases hrhi with ⟨h0, h1, h2, h3⟩
    have hr0 := bxsA_lo_zero (V4.ofList cp) ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ 1 K hKd ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ r hr
    have hprs : ∀ s, sumCrn1 r.lo.v1 r.hi.v1 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3
        (mp (fun u => let t3 := (packNT NT).get u.v0 z3A; (((t3.get u.v1 z2A).get u.v2 z1A).get u.v3 0, t3)) (crnA (V4.ofList cp) t As s)) =
        prs NT cp 1 As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] s := fun s => by
      obtain ⟨hcrn_eq, hcrn_le⟩ := crnA_eq cp hcp t As hAs4 htk s
      unfold sumCrn1 prs
      rw [sumCrn_gen (fun t3 => cntP3 t3 r.lo.v1 r.hi.v1 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3), zero_add, mp_eq, List.map_map, fL_eq, fL_eq, fL_eq, an_eq, zero_add]
      have hg1 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1 = r.lo.toList := rfl
      have hg2 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 2 = r.hi.toList := rfl
      have hg3 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 3 = t.toList := rfl
      rw [hg1, hg2, hg3, ← hcrn_eq, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      have hule := hcrn_le u hu
      have hu0 := hule.1
      simp only [Function.comp_def, fL_eq]
      have hnlk : ((((packNT NT).get u.v0 z3A).get u.v1 z2A).get u.v2 z1A).get u.v3 0 = nlk NT u.toList :=
        nlkA_packNT NT hule
      have hcnt : cntP3 ((packNT NT).get u.v0 z3A) r.lo.v1 r.hi.v1 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 =
          cntP NT r.lo.toList (hiD 1 u.toList r.hi.toList) := by
        unfold cntP hiD dif V4.toList
        have hhi1 : tab 4 (fun k => cond (Nat.ble (Nat.succ k) 1) (P512G.get 0 [u.v0, u.v1, u.v2, u.v3] k) (P512G.get 0 [r.hi.v0, r.hi.v1, r.hi.v2, r.hi.v3] k)) = [u.v0, r.hi.v1, r.hi.v2, r.hi.v3] := rfl
        rw [hhi1, hr0.1 le_rfl]
        dsimp only [P512G.get, cond, Nat.beq]
        exact cntP3_eq NT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hnlk, hcnt]; rfl
    rw [hprs 0, hprs 1]
  · -- d = 2
    dsimp only [Nat.beq, Bool.rec]
    refine hfl_itB _ hgrd_le _ fun t ht r hr => ?_
    obtain ⟨ht_le, htk⟩ := hgrd_le t ht
    obtain ⟨_, hrlo, hrhi⟩ := (bxsA_eq cp hcp ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ ⟨ht_le, h0le, htop_le⟩ K hK4).2 r hr
    rcases hrlo with ⟨l0, l1, l2, l3⟩
    rcases hrhi with ⟨h0, h1, h2, h3⟩
    have hr0 := bxsA_lo_zero (V4.ofList cp) ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ 2 K hKd ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ r hr
    have hprs : ∀ s, sumCrn2 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3
        (mp (fun u => let t2 := ((packNT NT).get u.v0 z3A).get u.v1 z2A; ((t2.get u.v2 z1A).get u.v3 0, t2)) (crnA (V4.ofList cp) t As s)) =
        prs NT cp 2 As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] s := fun s => by
      obtain ⟨hcrn_eq, hcrn_le⟩ := crnA_eq cp hcp t As hAs4 htk s
      unfold sumCrn2 prs
      rw [sumCrn_gen (fun t2 => cntP2 t2 r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3), zero_add, mp_eq, List.map_map, fL_eq, fL_eq, fL_eq, an_eq, zero_add]
      have hg1 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1 = r.lo.toList := rfl
      have hg2 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 2 = r.hi.toList := rfl
      have hg3 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 3 = t.toList := rfl
      rw [hg1, hg2, hg3, ← hcrn_eq, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      have hule := hcrn_le u hu
      have hu0 := hule.1; have hu1 := hule.2.1
      simp only [Function.comp_def, fL_eq]
      have hnlk : ((((packNT NT).get u.v0 z3A).get u.v1 z2A).get u.v2 z1A).get u.v3 0 = nlk NT u.toList :=
        nlkA_packNT NT hule
      have hcnt : cntP2 (((packNT NT).get u.v0 z3A).get u.v1 z2A) r.lo.v2 r.hi.v2 r.lo.v3 r.hi.v3 =
          cntP NT r.lo.toList (hiD 2 u.toList r.hi.toList) := by
        unfold cntP hiD dif V4.toList
        have hhi2 : tab 4 (fun k => cond (Nat.ble (Nat.succ k) 2) (P512G.get 0 [u.v0, u.v1, u.v2, u.v3] k) (P512G.get 0 [r.hi.v0, r.hi.v1, r.hi.v2, r.hi.v3] k)) = [u.v0, u.v1, r.hi.v2, r.hi.v3] := rfl
        rw [hhi2, hr0.1 (by norm_num), hr0.2.1 le_rfl]
        dsimp only [P512G.get, cond, Nat.beq]
        exact cntP2_eq NT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hnlk, hcnt]; rfl
    rw [hprs 0, hprs 1]
  · -- d = 3
    dsimp only [Nat.beq, Bool.rec]
    refine hfl_itB _ hgrd_le _ fun t ht r hr => ?_
    obtain ⟨ht_le, htk⟩ := hgrd_le t ht
    obtain ⟨_, hrlo, hrhi⟩ := (bxsA_eq cp hcp ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ ⟨ht_le, h0le, htop_le⟩ K hK4).2 r hr
    rcases hrlo with ⟨l0, l1, l2, l3⟩
    rcases hrhi with ⟨h0, h1, h2, h3⟩
    have hr0 := bxsA_lo_zero (V4.ofList cp) ⟨t, ⟨0,0,0,0⟩, V4.top (V4.ofList cp)⟩ 3 K hKd ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ r hr
    have hprs : ∀ s, sumCrn3 r.lo.v3 r.hi.v3
        (mp (fun u => let t1 := (((packNT NT).get u.v0 z3A).get u.v1 z2A).get u.v2 z1A; (t1.get u.v3 0, t1)) (crnA (V4.ofList cp) t As s)) =
        prs NT cp 3 As [r.t.toList, r.lo.toList, r.hi.toList, t.toList] s := fun s => by
      obtain ⟨hcrn_eq, hcrn_le⟩ := crnA_eq cp hcp t As hAs4 htk s
      unfold sumCrn3 prs
      rw [sumCrn_gen (fun t1 => cntP1 t1 r.lo.v3 r.hi.v3), zero_add, mp_eq, List.map_map, fL_eq, fL_eq, fL_eq, an_eq, zero_add]
      have hg1 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 1 = r.lo.toList := rfl
      have hg2 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 2 = r.hi.toList := rfl
      have hg3 : P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList, t.toList] 3 = t.toList := rfl
      rw [hg1, hg2, hg3, ← hcrn_eq, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      have hule := hcrn_le u hu
      have hu0 := hule.1; have hu1 := hule.2.1; have hu2 := hule.2.2.1
      simp only [Function.comp_def, fL_eq]
      have hnlk : ((((packNT NT).get u.v0 z3A).get u.v1 z2A).get u.v2 z1A).get u.v3 0 = nlk NT u.toList :=
        nlkA_packNT NT hule
      have hcnt : cntP1 ((((packNT NT).get u.v0 z3A).get u.v1 z2A).get u.v2 z1A) r.lo.v3 r.hi.v3 =
          cntP NT r.lo.toList (hiD 3 u.toList r.hi.toList) := by
        unfold cntP hiD dif V4.toList
        have hhi3 : tab 4 (fun k => cond (Nat.ble (Nat.succ k) 3) (P512G.get 0 [u.v0, u.v1, u.v2, u.v3] k) (P512G.get 0 [r.hi.v0, r.hi.v1, r.hi.v2, r.hi.v3] k)) = [u.v0, u.v1, u.v2, r.hi.v3] := rfl
        rw [hhi3, hr0.1 (by norm_num), hr0.2.1 (by norm_num), hr0.2.2 le_rfl]
        dsimp only [P512G.get, cond, Nat.beq]
        exact cntP1_eq NT (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hnlk, hcnt]; rfl
    rw [hprs 0, hprs 1]

theorem sbs_mem_sub {l As : List ℕ} (hAs : As ∈ sbs l) : ∀ k ∈ As, k ∈ l := by
  induction l generalizing As with
  | nil => intro k hk; simp [sbs] at hAs; subst hAs; exact nomatch hk
  | cons a ls ih =>
    change As ∈ app (sbs ls) (mp (fun s => a :: s) (sbs ls)) at hAs
    rw [app_eq, mp_eq, List.mem_append, List.mem_map] at hAs
    rcases hAs with h1 | ⟨s, hs, rfl⟩
    · exact fun k hk => List.mem_cons_of_mem _ (ih h1 k hk)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs k hk')

theorem gTBA_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7) {d : ℕ} (hd : d ≤ 3) :
    gTBA NT cp d = gTB NT cp d := by
  unfold gTBA gTB
  rw [fT4A_eq, fV4_eq, fV4_eq, fN2_eq, mp_eq, mp_eq]
  refine List.map_congr_left fun As hAs => ?_
  have hAs_lt : ∀ k ∈ As, k < d := fun k hk => List.mem_range.mp (sbs_mem_sub hAs k hk)
  have hlvs_mem : ∀ k ∈ lvs d, d + 1 ≤ k ∧ k < 4 := by
    have : ∀ d ≤ 3, ∀ k ∈ lvs d, d + 1 ≤ k ∧ k < 4 := by decide
    exact this d hd
  unfold gAsA gAs
  rw [mp_eq, mp_eq, mp_eq, mp_eq]
  congr 1
  · refine List.map_congr_left fun K hK => gBA_eq NT cp hcp hd As K hAs_lt fun k hk => ?_
    have := hlvs_mem k (sbs_mem_sub hK k hk); omega
  · congr 1
    refine List.map_congr_left fun K hK => gBA_eq NT cp hcp hd As (d :: K) hAs_lt fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk'
    · omega
    · have := hlvs_mem k (sbs_mem_sub hK k hk'); omega

theorem clsA_eq (cp : List ℕ) (hcp : (V4.ofList cp).le 7) (As : List ℕ) (hAs : ∀ k ∈ As, k < 4) (s : ℕ) :
    (clsA (V4.ofList cp) As s).map (fun r => [r.1.toList, r.2.toList]) = cls cp As s ∧
    ∀ r ∈ clsA (V4.ofList cp) As s, r.1.le 8 ∧ r.2.le 8 := by
  induction As generalizing s with
  | nil =>
    unfold clsA cls; simp only [bool_rec_beq, cond_beq]
    split_ifs
    · exact ⟨rfl, fun r hr => by simp at hr; subst hr; exact ⟨V4.top_le hcp, V4.top_le hcp⟩⟩
    · exact ⟨rfl, fun r hr => nomatch hr⟩
  | cons k ks ih =>
    have hk4 : k < 4 := hAs k List.mem_cons_self
    have hks := fun x hx => hAs x (List.mem_cons_of_mem _ hx)
    obtain ⟨heq1, hle1⟩ := ih hks s
    obtain ⟨heq2, hle2⟩ := ih hks (Nat.sub 1 s)
    have h1 : clsA (V4.ofList cp) (k :: ks) s =
        ((clsA (V4.ofList cp) ks s).flatMap fun r => (List.range (Nat.succ ((V4.ofList cp).get4 k))).map fun z => (r.1.st k z, r.2.st k (Nat.succ z))) ++
        ((clsA (V4.ofList cp) ks (Nat.sub 1 s)).flatMap fun r => (List.range (Nat.succ ((V4.ofList cp).get4 k))).map fun z => (r.1.st k z, r.2.st k z)) := by
      change app (fm _ _) (fm _ _) = _; rw [app_eq, fm_eq, fm_eq]
      congr 1 <;> refine List.flatMap_congr fun _ _ => ?_ <;> (unfold tab; rw [mp_eq])
    have h2 : cls cp (k :: ks) s =
        ((cls cp ks s).flatMap fun r => (List.range (Nat.succ (P512G.get 0 cp k))).map fun z => [st (P512G.get [] r 0) k z, st (P512G.get [] r 1) k (Nat.succ z)]) ++
        ((cls cp ks (Nat.sub 1 s)).flatMap fun r => (List.range (Nat.succ (P512G.get 0 cp k))).map fun z => [st (P512G.get [] r 0) k z, st (P512G.get [] r 1) k z]) := by
      change app (fm _ _) (fm _ _) = _; rw [app_eq, fm_eq, fm_eq]
      congr 1 <;> refine List.flatMap_congr fun _ _ => ?_ <;> (unfold tab; rw [mp_eq])
    rw [h1, h2]
    have hck : (V4.ofList cp).get4 k ≤ 7 := by
      interval_cases k
      · exact hcp.1
      · exact hcp.2.1
      · exact hcp.2.2.1
      · exact hcp.2.2.2
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_flatMap, List.map_flatMap, ← heq1, ← heq2, List.flatMap_map, List.flatMap_map]
      congr 1 <;> refine List.flatMap_congr fun r _ => ?_ <;> (
        rw [List.map_map, V4.get4_ofList cp hk4]
        refine List.map_congr_left fun z _ => ?_
        simp only [Function.comp_def]
        rw [V4.st_toList _ hk4, V4.st_toList _ hk4]; rfl)
    · intro r' hr'
      rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hr'
      rcases hr' with ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩
      · rw [List.mem_map] at hr'; obtain ⟨z, hz, rfl⟩ := hr'; have := List.mem_range.mp hz
        exact ⟨V4.st_le (hle1 r hr).1 (by omega), V4.st_le (hle1 r hr).2 (by omega)⟩
      · rw [List.mem_map] at hr'; obtain ⟨z, hz, rfl⟩ := hr'; have := List.mem_range.mp hz
        exact ⟨V4.st_le (hle2 r hr).1 (by omega), V4.st_le (hle2 r hr).2 (by omega)⟩

theorem gXA_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7)
    {d : ℕ} (hd : d ≤ 3) (K : List ℕ) (hK : ∀ k ∈ K, k < 4) {t u : V4} (ht : t.le 8) (hu : u.le 8) :
    gXA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp))
      (nlkA (packNT NT) (V4.top (V4.ofList cp))) d K t u = gX NT cp d K t.toList u.toList := by
  have h0le : (⟨0,0,0,0⟩ : V4).le 8 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hbxs_eq, hbxs_le⟩ := bxsA_eq cp hcp ⟨t, ⟨0,0,0,0⟩, u⟩ ⟨ht, h0le, hu⟩ K hK
  change _ = bxs cp [t.toList, [0, 0, 0, 0], u.toList] K at hbxs_eq
  unfold gXA gX
  rw [list_rec_flt, List.append_nil, ← hbxs_eq]
  have hgen : ∀ (bs : List Box3) (hbs : ∀ r ∈ bs, r.t.le 8 ∧ r.lo.le 8 ∧ r.hi.le 8),
      flt (fun r => cntPA (packNT NT) r.lo r.hi)
          (fun r n => encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n r.t) bs =
      flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
          (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
          (bs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList]) := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons r rs ih =>
      intro hbs
      obtain ⟨hrt, hlo, hhi⟩ := hbs r List.mem_cons_self
      have ih' := ih fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      have h1 : flt (fun r => cntPA (packNT NT) r.lo r.hi)
          (fun r n => encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d n r.t) (r :: rs) =
          if cntPA (packNT NT) r.lo r.hi = 0 then flt _ _ rs else encAFast (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d (cntPA (packNT NT) r.lo r.hi) r.t :: flt _ _ rs :=
        (fN_eq _ _).trans (cond_beq _ _ _ _)
      have h2 : flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
          (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
          ([r.t.toList, r.lo.toList, r.hi.toList] :: rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList]) =
          if cntP NT r.lo.toList r.hi.toList = 0
          then flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
            (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
            (rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList])
          else enc NT cp d (cntP NT r.lo.toList r.hi.toList) r.t.toList ::
            flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
              (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
              (rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList]) := by
        have hstep : flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
            (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
            ([r.t.toList, r.lo.toList, r.hi.toList] :: rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList]) =
            if (fL (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList] 1) fun lo => fL (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList] 2) fun hi => cntP NT lo hi) = 0
            then flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
              (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
              (rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList])
            else (fL (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList] 0) fun t => enc NT cp d (fL (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList] 1) fun lo => fL (P512G.get [] [r.t.toList, r.lo.toList, r.hi.toList] 2) fun hi => cntP NT lo hi) t) ::
              flt (fun r => fL (P512G.get [] r 1) fun lo => fL (P512G.get [] r 2) fun hi => cntP NT lo hi)
                (fun r n => fL (P512G.get [] r 0) fun t => enc NT cp d n t)
                (rs.map fun r => [r.t.toList, r.lo.toList, r.hi.toList]) :=
          (fN_eq _ _).trans (cond_beq _ _ _ _)
        rw [hstep, fL_eq, fL_eq, fL_eq]; rfl
      rw [List.map_cons, h1, h2, cntPA_eq NT hlo hhi, ih', encAFast_eq NT cp hcp hd _ hrt]
  exact hgen _ hbxs_le

theorem gClA_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7)
    {d : ℕ} (hd : d ≤ 3) (l : List (V4 × V4)) (hl : ∀ r ∈ l, r.1.le 8 ∧ r.2.le 8) :
    gClA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp))
      (nlkA (packNT NT) (V4.top (V4.ofList cp))) d l =
    gCl NT cp d (l.map fun r => [r.1.toList, r.2.toList]) := by
  have hlvs4 : ∀ K ∈ sbs (lvs d), ∀ k ∈ K, k < 4 := fun K hK k hk => by
    have : ∀ d ≤ 3, ∀ k ∈ lvs d, k < 4 := by decide
    exact this d hd k (sbs_mem_sub hK k hk)
  induction l with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := hl r List.mem_cons_self
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, gCl_cons]
    have hcons : gClA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d (r :: rs) =
        Bool.rec (motive := fun _ => T4)
          ((mp (fun K => Bool.rec (gXA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d K r.1 r.2) [] (emp K)) (sbs (lvs d))) ::
            gClA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d rs)
          (gClA (packNT NT) (V4.ofList cp) (V4.top (V4.ofList cp)) (nlkA (packNT NT) (V4.top (V4.ofList cp))) d rs)
          (Nat.beq (nlkA (packNT NT) r.2) 0) := rfl
    rw [hcons, bool_rec_beq, nlkA_packNT NT h2]
    change (if nlk NT r.2.toList = 0 then _ else _) = if nlk NT r.2.toList = 0 then _ else _
    split_ifs
    · exact ih'
    · rw [ih']; congr 1
      rw [mp_eq, mp_eq]
      refine List.map_congr_left fun K hK => ?_
      rw [bool_rec_eq]; cases h : emp K
      · exact gXA_eq NT cp hcp hd K (hlvs4 K hK) h1 h2
      · rfl

theorem gTCA_eq (NT : T4) (cp : List ℕ) (hcp : (V4.ofList cp).le 7) {d : ℕ} (hd : d ≤ 3) :
    gTCA NT cp d = gTC NT cp d := by
  unfold gTCA gTC
  rw [fT4A_eq, fV4_eq, fV4_eq, fN2_eq, mp_eq, mp_eq]
  refine List.map_congr_left fun As hAs => ?_
  have hAs4 : ∀ k ∈ As, k < 4 := fun k hk => by have := List.mem_range.mp (sbs_mem_sub hAs k hk); omega
  unfold gCsA gCs gC
  obtain ⟨heq0, hle0⟩ := clsA_eq cp hcp As hAs4 0
  obtain ⟨heq1, hle1⟩ := clsA_eq cp hcp As hAs4 1
  rw [gClA_eq NT cp hcp hd _ hle0, gClA_eq NT cp hcp hd _ hle1, heq0, heq1]

end
end FastKernel
end Pair54.Local11.Fan
