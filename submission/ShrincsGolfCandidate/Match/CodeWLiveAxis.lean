-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveHalf

/-! A middle visitor in the current group has only two destinations.
Use 24 scores per child count and exact 96-bit weights until the last
division by the size of the sample space and the target rank factors. -/
namespace Pair54.Row.Live.Axis
open ShrincsGolfCandidate.CodeW Mean Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {r : Fin 15} {U a b k q i d : ℕ} {s : Bool}

structure Middle (r : Fin 15) : Prop where
  lo : 2 ≤ r.val
  hi : r.val < 14

theorem width (h : Middle r) : roundL r.val = 3 := by
  simp [roundL,not_lt.mpr h.lo,h.hi]

theorem next (h : Middle r) (l x : Branch r) :
    nt r.val 0 l.val x.val = if x.val = l.val then 0 else 3 := by
  have m : ml (r.val+1) = 8 := by have := h.lo; simp [ml]; omega
  have lt (y : Branch r) : y.val < 8 := by
    simpa only [width h] using! branch_lt h.hi y
  rw [nt,m,Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt l)]
  split <;> rfl

theorem only (h : Middle r) (κ : State q) (l : Branch r) (v : Batch r q) :
    children κ l v 2 = 0 := by
  unfold children popAt
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hg,e⟩ := mem_filter.mp hi
  change nt r.val (κ i) l.val (v i).1.val = 2 at e
  rw [dest_eq l (v i) _ (mem_filter.mp hg).2,dest,next h] at e
  split at e <;> contradiction

def point (a b : ℕ) := Radix.state4 a b 0 0
theorem state_exists (a b : ℕ) : ∃ κ : State (a+b), population κ = point a b :=
  realize _ (by simp [point,Radix.state4,load,Fin.sum_univ_four])

theorem coeff_eq (h : Middle r) (κ : State q) (e : population κ = point a b)
    (U : ℕ) (s : Bool) (k : ℕ) (z : Cell) :
    coeff U s r a b k z = umean (Batch r q) fun v =>
      massAt k z (portion U s r κ (bundle (origin r) v)) (children κ (origin r) v) := by
  rw [rankLaw_eq U s h.hi,e]
  rfl

theorem off (h : Middle r) (U : ℕ) (s : Bool) (a b k i t d : ℕ) (ht : t ≠ 0) :
    coeff U s r a b k (⟨i,t⟩,d) = 0 := by
  obtain ⟨κ,e⟩ := state_exists a b
  rw [coeff_eq h κ e]
  have none (v : Batch r (a+b)) (x : ℚ) :
      key x (children κ (origin r) v) ≠ (⟨i,t⟩,d) := by
    intro he
    have := congrArg (fun z : Cell => z.1.2) he
    exact ht (this.symm.trans (only h _ _ _))
  simp [massAt,none,umean]

def label (m : ℕ) := min 23 (Nat.log2 (2*255^5/m^5)/2)
def weight (k m : ℕ) := if m = 0 then 0 else m^k
def index (i d : ℕ) := 24*i+d
open P512S (Leaf)
open PWS (Wd tw)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_restrict_finset)

def liftLeaf (h : Middle r) : Leaf ≃ Branch r :=
  finCongr (by rw [if_pos h.hi,width h]; rfl)

abbrev Play (q : ℕ) := (Fin q → Leaf) × (Fin q → Wd)
def deal (h : Middle r) : Play q ≃ Batch r q :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Leaf) (fun _ => Wd)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) ((liftLeaf h).prodCongr (Local11.rank15 r h.lo h.hi)))

theorem full (κ : State (a+b)) (e : population κ = point a b) :
    group κ = univ :=
  eq_univ_of_card _ (by rw [group_size,e,Fintype.card_fin]; rfl)

theorem owner (κ : State (a+b)) (e : population κ = point a b) (j) : κ j ≤ 1 :=
  (mem_filter.mp (show j ∈ group κ by rw [full κ e]; exact mem_univ _)).2

theorem portion_eq (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (ha : 0 < a) (U : ℕ) (s : Bool) (x : Fin (a+b) → Leaf) (v : Fin (a+b) → Wd) :
    portion U s r κ (bundle (origin r) (deal h (x,v))) =
      (tw (layer κ 0) 0 x (fun i => v i) : ℚ)/255 := by
  classical
  have nc : (layer κ 0).Nonempty := card_pos.mp (show 0 < population κ 0 by rw [e]; exact ha)
  rw [← PWS.frZ_tw _ _ _ _ (Or.inl nc),PWS.frZ,portion,← umean_equiv (Local11.rank15 r h.lo h.hi)]
  apply umean_congr
  intro w
  apply if_congr _ rfl rfl
  have nz : ∃ i, κ i = 0 := by simpa [layer,Finset.Nonempty] using nc
  simp only [accepts,PWS.covZ,nc,nz,true_implies,true_or,and_true,true_and,bundle,tip,h.hi,if_true,
    show r.val ≠ 14 by have := h.hi; omega,false_and,or_false,width h]
  refine ⟨fun f j => ?_,fun f j hj => ?_⟩
  · rcases f j j.isLt with ⟨i,hi,hx,hb⟩ | he
    · refine Or.inl ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,hx,?_⟩
      rw [Local11.digit15 (U := U) s r h.lo h.hi w,Local11.digit15 (U := U) s r h.lo h.hi (v i)]
      exact hb
    · refine Or.inr fun y hy hz => ?_
      obtain ⟨i,_,hi⟩ := he y.val y.isLt hy hz
      exact ⟨i, Fin.ext hi⟩
  · rcases f ⟨j,hj⟩ with ⟨i,hx,hb⟩ | he
    · refine Or.inl ⟨i.val,(mem_filter.mp i.property).2,hx,?_⟩
      rw [Local11.digit15 (U := U) s r h.lo h.hi w,Local11.digit15 (U := U) s r h.lo h.hi (v i)] at hb
      exact hb
    · refine Or.inr fun y hy ha hb => ?_
      obtain ⟨i,hi⟩ := he ⟨y,hy⟩ ha hb
      exact ⟨i,owner κ e i,congrArg Fin.val hi⟩

end
end Pair54.Row.Live.Axis


/-! Specialize the threshold sum from CodeWTB to the fifth-power
score and the zero-mass convention for moment zero. The same 800
grid points serve every visitor population and all three routes. -/
namespace Pair54.Row.Live.Axis
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
open P512S (Leaf FS fl nu get_mem get_out Sb fil_sum FS_nat sum800 fc_eq)
open PWS (Wd tw tau Tc tau_cap pbn TT_eq TT_shape pb_eq)
open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL (TT pt pts)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac fN_eq get_tab get_mp ac_eq fo_eq sumR)

def entry (m B T : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun _ _ => Nat.mul (Nat.pow T m) (Nat.pow B (label T))) T

theorem entry_eq (m B T : ℕ) : entry m B T = weight m T * B ^ label T := by
  cases T with
  | zero => rw [weight,if_pos rfl,zero_mul]; rfl
  | succ n => rw [weight,if_neg (Nat.succ_ne_zero n)]; rfl

noncomputable def gG (m B a b c : ℕ) : ℕ := if a < 10 ∧ b < 10 ∧ c < 8 then entry m B (Tc a b c) else 0

theorem G_eq (m B a b c : ℕ) : g3 (mp (mp (mp (entry m B))) TT) a b c = gG m B a b c := by
  unfold g3
  rw [get_mp (mp (mp (entry m B))) (d := []) (d' := []) rfl, get_mp (mp (entry m B)) (d := []) (d' := []) rfl,
    get_mp (entry m B) (d := 0) (d' := 0) rfl]
  unfold gG
  split_ifs with h
  · exact congrArg _ (TT_eq h.1 h.2.1 h.2.2)
  · have hz : get 0 (get [] (get [] TT a) b) c = 0 := by
      by_cases ha : a < 10
      · have h1 := TT_shape.2 _ (get_mem [] TT (TT_shape.1.symm ▸ ha))
        by_cases hb : b < 10
        · have h2 := h1.2 _ (get_mem [] _ (h1.1.symm ▸ hb))
          exact get_out _ _ (by rw [h2]; by_contra hc; exact h ⟨ha, hb, by omega⟩)
        · rw [get_out [] (get [] TT a) (by rw [h1.1]; omega)]; rfl
      · rw [get_out [] TT (by rw [TT_shape.1]; omega)]; rfl
    rw [hz]; rfl

noncomputable def zN (m B Y q a b : ℕ) : ℕ :=
  Nat.sub (zp (P512L.own (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) 1) (frn q Y) a b)
    (zp (P512L.own (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) 2) (frn q Y) a b)

theorem zp_eq (m B Y : ℕ) {q a b i : ℕ} (ha : a < 8) (hb : b ≤ q) :
    (zp (P512L.own (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) i) (frn q Y) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z) ^ a * FS (fl x y z) b Y) := by
  set G := mp (mp (mp (entry m B))) TT
  have hp : pts G Y = (List.range 800).map fun i => pt G Y (i / 80) (i / 8 % 10) (i % 8) := by
    unfold pts tab
    simp only [fN_eq]
    exact fo_eq _ _ _ |>.trans (by rw [List.foldr_cons_eq_append]; simp; intros; rfl)
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (P512L.own (tab 8 fun S => fil S (pts G Y)) i) S) a) (get 0 (get [] (frn q Y) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 : ℕ) : ℤ) ^ a * FS (Sb S) b Y
          else 0 := fun S hS => by
    rw [mem_range] at hS
    unfold P512L.own frn
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, ac_eq, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, fil_sum,
      hp, List.map_map, sumR, Nat.mul_eq, Nat.cast_mul, ← FS_nat hS, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [Function.comp, e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have k1 : k / 80 < 10 := by omega
  have k2 : k / 8 % 10 < 10 := by omega
  have k3 : k % 8 < 8 := by omega
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have e3 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 = Tc (k / 80) (k / 8 % 10) (k % 8) * Y + pbn (k / 80) (k / 8 % 10) (k % 8) := by
    rw [← TT_eq k1 k2 k3, ← pb_eq k1 k2 k3]; rfl
  rw [e3]; push_cast; ring

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum over all outcomes. -/
theorem zN_eq (m B Y : ℕ) {q s : ℕ} (M : Finset Z) (l : Leaf) (hs : Fintype.card Z = s) (hM : M.card < 8) (hq : s ≤ q) :
    zN m B Y q M.card (s - M.card) = ∑ r : Z → Leaf, ∑ v : M → Wd, entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card := by
  have h := PWS.count M l Y (fun a b c => (gG m B a b c : ℤ)) (fun b c => by simp [gG]) (fun a c => by simp [gG])
    fun a b => by simp [gG]
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  have e : ∀ r v, gG m B (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) =
      entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) := fun r v =>
    if_pos ⟨Nat.lt_succ_of_le (c0 r v), Nat.lt_succ_of_le (c1 r v), Nat.lt_succ_of_le (c2 r v)⟩
  simp only [e] at h
  have hb : s - M.card ≤ q := by omega
  have p1 := zp_eq m B Y (i := 1) hM hb
  have p2 := zp_eq m B Y (i := 2) hM hb
  have d : ∀ x y z, nu (fun a b c => (gG m B a b c : ℤ)) x y z = ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) 1 : ℕ) : ℤ) -
      ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) 2 : ℕ) : ℤ) := fun x y z => by
    change _ = ((dP _ x y z : ℕ) : ℤ) - ((dN _ x y z : ℕ) : ℤ)
    unfold dP dN nu
    simp only [G_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  simp only [d, sub_mul, sum_sub_distrib, hs] at h
  rw [← p1, ← p2] at h
  have h' : ((∑ r : Z → Leaf, ∑ v : M → Wd, entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) h
  unfold zN
  rw [Nat.sub_eq]
  omega

end

end
end Pair54.Row.Live.Axis

namespace Pair54.Row.Live.Axis
open PD0
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def den (a b k : ℕ) := 8^(a+b)*255^a*255^k
def packed (k a b : ℕ) := zN k (2^96) ((2^96)^24) 7 a b
def row (k a b : ℕ) : Bool :=
  fn (packed k a b) fun v =>
  fn (den a b k) fun t =>
  (List.range (a+b)).all fun i =>
    fn (((Radix.book k).law.getD (Flow.ix a b) []).getD i 0) fun w =>
    (List.range 24).all fun d =>
      Nat.beq (Nat.div (Nat.shiftLeft (End.field 96 v (index (i+1) d)) 176) t) (Radix.get w d)
def slab (k a : ℕ) := (List.range (8-a)).all (row k a)
theorem low0 : [1,2].all (slab 0) = true := by decide +kernel
theorem mid0 : [3,4].all (slab 0) = true := by decide +kernel
theorem top0 : [5,6,7].all (slab 0) = true := by decide +kernel
theorem low1 : [1,2].all (slab 1) = true := by decide +kernel
theorem mid1 : [3,4].all (slab 1) = true := by decide +kernel
theorem top1 : [5,6,7].all (slab 1) = true := by decide +kernel
theorem low2 : [1,2].all (slab 2) = true := by decide +kernel
theorem mid2 : [3,4].all (slab 2) = true := by decide +kernel
theorem top2 : [5,6,7].all (slab 2) = true := by decide +kernel

theorem slabs {k a : ℕ} (hk : k ≤ 2) (ha : 0 < a) (hu : a ≤ 7) : slab k a = true := by
  have first : [1,2].all (slab k) = true := by interval_cases k; exacts [low0,low1,low2]
  have next : [3,4].all (slab k) = true := by interval_cases k; exacts [mid0,mid1,mid2]
  have last : [5,6,7].all (slab k) = true := by interval_cases k; exacts [top0,top1,top2]
  by_cases h : a ≤ 2
  · exact List.all_eq_true.mp first _ (by simp; omega)
  by_cases g : a ≤ 4
  · exact List.all_eq_true.mp next _ (by simp; omega)
  exact List.all_eq_true.mp last _ (by simp; omega)
end
end Pair54.Row.Live.Axis

/-! Read the middle transitions and discharge the terminal and middle
arguments together. The word of a foreign visitor is averaged away. -/
namespace Pair54.Row.Live.Axis
open ShrincsGolfCandidate.CodeW Mean Finset Function
open P512S (Leaf)
open PWS (Wd tw)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_restrict_finset)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {r : Fin 15} {U a b k q i d : ℕ} {s : Bool}

abbrev Trial (M : Finset (Fin q)) := (Fin q → Leaf) × (M → Wd)
def hits (x : Fin q → Leaf) := (univ.filter fun i => x i = 0).card
def n (M : Finset (Fin q)) (v : Trial M) := tw M 0 v.1 v.2
def code (M : Finset (Fin q)) (v : Trial M) := index (hits v.1) (label (n M v))

theorem same (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (x : Fin (a+b) → Leaf) (v : Fin (a+b) → Wd) :
    children κ (origin r) (deal h (x,v)) 0 = hits x := by
  rw [children,popAt,full κ e,hits]
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  change nt r.val (κ j) _ _ = 0 ↔ _
  rw [dest_eq (origin r) (deal h (x,v) j) _ (owner κ e j),dest,next h]
  change (if (x j).val = (0 : Leaf).val then (0 : Fin 4) else 3) = 0 ↔ _
  simp only [Fin.val_inj]
  split <;> simp_all

theorem small (M : Finset (Fin q)) (hq : q ≤ 7) (hk : k ≤ 2) :
    (∑ v : Trial M, weight k (n M v)) < 2^96 := by
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 255^2) ?_) ?_
  · intro v _
    rw [weight]
    split
    · exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (PWS.Tc_le _ _ _) k).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
  have hm := (card_le_univ M).trans (by simpa using hq)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right
    (by decide) hq) (Nat.pow_le_pow_right (by decide) hm))) (by decide)

theorem packed_eq (M : Finset (Fin (a+b))) (hm : M.card = a) (hq : a+b ≤ 7) (k : ℕ) :
    packed k a b = ∑ v : Trial M, (2^96)^(code M v) * weight k (n M v) := by
  have t := zN_eq k (2^96) ((2^96)^24) M 0 (Fintype.card_fin _) (by omega) hq
  rw [hm, Nat.add_sub_cancel_left] at t
  rw [packed,t,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  rw [entry_eq,code,index,pow_add,pow_mul,n,hits,tw]
  ring

def bucket (k i d : ℕ) (M : Finset (Fin q)) (v : Trial M) :=
  (↑(if code M v = index i d then weight k (n M v) else 0 : ℕ) : ℚ) / 255^k

theorem at_label (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (ha : 0 < a) (x : Fin (a+b) → Leaf) (v : Fin (a+b) → Wd) (hd : d < 24) :
    massAt k (⟨i,0⟩,d) (portion U s r κ (bundle (origin r) (deal h (x,v))))
      (children κ (origin r) (deal h (x,v))) =
    bucket k i d (layer κ 0) (x,fun j => v j) := by
  let M := layer κ 0
  let y : Trial M := (x,fun j => v j)
  rw [massAt,portion_eq h κ e ha,bucket]
  change (if (n M y : ℚ)/255 ≠ 0 ∧ key ((n M y : ℚ)/255) _ = _ then _ else _) = _
  by_cases z : n M y = 0
  · simp [M,y,n] at z
    simp [weight,M,y,n,z]
  have nz : (n M y : ℚ)/255 ≠ 0 := div_ne_zero (by exact_mod_cast z) (by norm_num)
  have tag : min 23 (logScore ((n M y : ℚ)/255)) = label (n M y) := by
    simpa only [Nat.cast_ofNat] using! congrArg (min 23) (logScore_ratio (n M y) 255)
  have eq : key ((n M y : ℚ)/255) (children κ (origin r) (deal h (x,v))) = (⟨i,0⟩,d) ↔
      code M y = index i d := by
    simp only [key,only h,same h κ e,tag,code,index,Prod.mk.injEq,Sigma.mk.injEq,heq_eq_eq,and_true]
    have lt : label (n M y) ≤ 23 := min_le_left _ _
    change (hits x = i ∧ label (n M y) = d) ↔ 24 * hits x + label (n M y) = _
    omega
  simp only [and_iff_right nz,eq]
  change (if code M y = _ then ((n M y : ℚ)/255)^k else 0) =
    (↑(if code M y = _ then weight k (n M y) else 0 : ℕ) : ℚ) / _
  rw [weight,if_neg z]
  split <;> simp [div_pow]

theorem main (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (ha : 0 < a) (hq : a+b ≤ 7) (hk : k ≤ 2) (hd : d < 24) :
    coeff U s r a b k (⟨i,0⟩,d) =
      (End.field 96 (packed k a b) (index i d) : ℚ) / den a b k := by
  let M := layer κ 0
  have hm : M.card = a := show population κ 0 = a by rw [e]; rfl
  calc
    _ = umean (Trial M) (bucket k i d M) := by
      rw [coeff_eq h κ e,← umean_equiv (deal h),umean_prod,umean_prod]
      apply umean_congr
      intro x
      simp only [at_label h κ e ha _ _ hd]
      exact umean_restrict_finset M (fun v => bucket k i d M (x,v))
    _ = _ := by
      rw [packed_eq M hm hq,End.field_sum _ _ _ _ (small M hq hk),umean,
        Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hm]
      simp only [bucket,← sum_div,← Nat.cast_sum,den]
      rw [div_div,mul_comm (255^k : ℚ)]
      push_cast
      rfl

theorem read (ha : 0 < a) (hq : a+b ≤ 7) (hk : k ≤ 2)
    (hi : 0 < i) (ht : i ≤ a+b) (hd : d < 24) :
    End.field 96 (packed k a b) (index i d) * 2^176 / den a b k =
      Radix.get (((Radix.book k).law.getD (Flow.ix a b) []).getD (i-1) 0) d := by
  have t := List.all_eq_true.mp (slabs hk ha (by omega)) b (List.mem_range.mpr (by omega))
  simp only [row,PD0.fn_eq] at t
  have eq := List.all_eq_true.mp (List.all_eq_true.mp t (i-1)
    (List.mem_range.mpr (by omega))) d (List.mem_range.mpr hd)
  have := Nat.eq_of_beq_eq_true eq
  rw [Nat.sub_add_cancel hi] at this
  convert this using 1
  exact congrArg (· / den a b k) (Nat.shiftLeft_eq _ _).symm

theorem digits (U : ℕ) (s : Bool) (hk : k ≤ 2) : Radix.Digits U k s := by
  intro r lo hi a b ha hm i t ht d hd pos
  have h : Middle r := ⟨lo,hi⟩
  by_cases z : t = 0
  · subst t
    obtain ⟨κ,e⟩ := state_exists a b
    rw [if_pos rfl,truncateCoeff,main h κ e ha hm hk hd,div_mul_eq_mul_div,
      ← Nat.cast_ofNat (R := ℚ) (n := 2),← Nat.cast_pow,← Nat.cast_mul,Nat.floor_div_eq_div]
    exact read ha hm hk pos ht hd
  rw [if_neg z,off h _ _ _ _ _ _ _ _ z]
  simp [truncateCoeff]

theorem law (U : ℕ) (s : Bool) (hk : k ≤ 2) : Radix.MiddleLaw U k s :=
  Radix.of_digits (digits U s hk)

open Radix in
theorem suffix_ok (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (t : ℕ) (ht : t ≤ 12)
    (rs : Fin (t+1) → Fin 15) (order : ∀ i, (rs i).val + t = 14 + i.val)
    (p : Pop) (hp : load p = q) (hj : d < 79) :
    bracket (suffix U q s k fine rs (test d) p)
      (lookup 7 d (mid q k t) p) (error q t) :=
  middle_chain (law U s hk) (End.terminal_ok U s hk) lq hq t ht rs order p hp hj

end
end Pair54.Row.Live.Axis

/-! The second head first averages the low visitors, then the
remaining ones. Positive owner count keeps the last extra group
visitor in column seven or earlier, even on a discarded row. -/
namespace Pair54.Row.Live.Radix
open Flow Finset Function ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q a b k j : ℕ}

theorem over_cap (bad : 7 < a+b) (hb : b < 8) (q k j h e : ℕ) :
    lowAt 7 (mid q k 12) a j h b e = 0 := by
  cases h with
  | zero =>
    rw [lowAt,mid,iterate,Stripe.step,at_cells _ _ _ _ _ _ hb,if_neg (by omega),get_zero]
  | succ h => rw [lowAt,if_neg (not_le.mpr bad)]

theorem head_low (q k j : ℕ) (ha : 0 < a) (h b e t : ℕ) (hb : b < 8) :
    (roundedBackground 1 2)^[h] (lookup 7 j (mid q k 12)) (state4 a b e t) =
      lowAt 7 (mid q k 12) a j h b e := by
  induction h generalizing b e t with
  | zero =>
    change (if b < 7+1-a then get (atH (mid q k 12) a b e) j else 0) = _
    split
    · rfl
    · exact (over_cap (by omega) hb q k j 0 e).symm
  | succ h ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 2 g p =
        (14*g (addClass p 3)+(g (addClass p 1)+g (addClass p 2)))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 1 * _ + 1 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_add,one_mul,one_mul,add_comm]
    rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ hb,ih _ _ _ hb]
    have eq (b e t : ℕ) (bad : 7 < a+b) :
        (roundedBackground 1 2)^[h] (lookup 7 j (mid q k 12)) (state4 a b e t) = 0 := by
      clear ih
      induction h generalizing b e t with
      | zero => exact if_neg (show ¬ b < 7+1-a by omega)
      | succ h ih =>
        rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ bad,ih _ _ _ (by omega),ih _ _ _ bad]
    rw [lowAt]
    split
    · rw [ih _ _ _ (by omega)]
    · rw [eq _ _ _ (by omega),over_cap (by omega) hb,over_cap (by omega) hb]

theorem head_rest (q k j : ℕ) (ha : 0 < a) (h o e t : ℕ) :
    (roundedBackground 1 3)^[o] ((roundedBackground 1 2)^[h] (lookup 7 j (mid q k 12)))
      (state4 a 0 e t) = restAt 7 (mid q k 12) a j h o e := by
  induction o generalizing e t with
  | zero => exact head_low q k j ha _ _ _ _ (by decide)
  | succ o ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 3 g p =
        (14*g (addClass p 3)+2*g (addClass p 2))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 0 * _ + 2 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_mul,zero_add,zero_add,add_comm]
    rw [iterate_succ_apply',step,add2,add3,ih,ih,restAt]

theorem head_suffix (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (rs : Fin 13 → Fin 15)
    (order : ∀ i, (rs i).val + 12 = 14 + i.val) (p : Pop)
    (ha : 0 < a) (e t : ℕ) (hp : a+e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (suffix U q s k fine rs (test j)) (state4 a 0 e t))
      (restAt 7 (mid q k 12) a j (p 2) (p 3) e) (error q 12+p 2+p 3) := by
  rw [← head_rest q k j ha _ _ _ t]
  apply propagate_error (by decide)
  intro u hu
  simp [load,state4,Fin.sum_univ_four] at hu
  exact Axis.suffix_ok U s hk lq hq 12 le_rfl rs order u (by rw [load,Fin.sum_univ_four]; omega) hj

theorem head_zero (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (rs : Fin 13 → Fin 15)
    (order : ∀ i, (rs i).val + 12 = 14 + i.val) (p : Pop)
    (e t : ℕ) (hp : e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (suffix U q s k fine rs (test j)) (state4 0 0 e t))
      0 (error q 12+p 2+p 3) := by
  let v := lookup 7 j (mid q k 12)
  have keep (c : Fin 4) (m : ℕ) (f : Pop → ℕ) (z : ∀ x : Pop, x 0 = 0 → f x = 0) :
      ∀ x : Pop, x 0 = 0 → (roundedBackground 1 c)^[m] f x = 0 := by
    induction m with
    | zero => exact z
    | succ m ih =>
      intro x hx
      have empty (d : Fin 4) (hd : d ≠ 0) : addClass x d 0 = 0 := by simp [addClass,hx,hd]
      have zero : traffic 1 c 0 = 0 := by unfold traffic; split_ifs <;> rfl
      unfold roundedBackground at ih
      rw [iterate_succ_apply',roundedBackground,rounded,Fin.sum_univ_four,zero,
        ih _ (empty 1 (by decide)),ih _ (empty 2 (by decide)),ih _ (empty 3 (by decide))]
      simp
  have z : ∀ x : Pop, x 0 = 0 → v x = 0 := by
    intro x hx
    rw [show v x = _ from lookup.eq_def _ _ _ _,hx]
    split
    next h => rw [no_mid _ _ _ _ (by omega),get_zero]
    next => rfl
  have zero := keep 3 (p 3) _ (keep 2 (p 2) v z) (state4 0 0 e t) rfl
  have err := propagate_error (r := 1) (by decide) p (suffix U q s k fine rs (test j)) v
    (error q 12) (state4 0 0 e t) (fun u hu => Axis.suffix_ok U s hk lq hq 12 le_rfl rs order u
      (by rw [hu]; simpa [load,state4,Fin.sum_univ_four] using hp) hj)
  rw [propagateNat,zero] at err
  exact err

def afterOne (q k j h o : ℕ) (i : Cell) :=
  if j < i.2 ∨ i.1.1 = 0 then 0 else
    restAt 7 (mid q k 12) i.1.1 (j-i.2) h o i.1.2

/-- Only the round-one coefficients still occur in this expression.
The continuation uses the verified packed middle and terminal rows. -/
theorem head_one (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (rs : Fin 13 → Fin 15)
    (order : ∀ i, (rs i).val + 12 = 14 + i.val) (κ : State q)
    (hm : population κ 0 + population κ 1 ≤ 7) (hj : j < 79) :
    let p := population κ
    bracket (localStep U s 1 κ fun x t =>
      x^k * suffix U q s k fine rs (fun u => test j (fine 1 p x+u)) t)
      (roundedDot (Live.cells (p 0+p 1)) (Live.coeff U s 1 (p 0) (p 1) k)
        (afterOne q k j (p 2) (p 3)))
      (error q 12+p 2+p 3+78*24*2^20+1) := by
  let p := population κ
  let F := fun d => suffix U q s k fine rs (fun u => test j (d+u))
  have drop (d) (hd : j < d) (u) : F d u = 0 := by
    have z := chain_bounds U s k (byPop fine) _ rs (representative q u)
      (fun i => test j (d+i)) 0 (fun i => by simp [test,show d+i ≠ j by omega])
    exact le_antisymm z.2 z.1
  apply fine_step U s (r := 1) (by decide) κ k (error q 12+p 2+p 3) F _
    (by omega) hm (drop _ hj)
  intro i hi
  refine ⟨transfer_le (by decide) _ _ _ _ (transfer_le (by decide) _ _ _ _ ?_) _,?_⟩
  · intro u
    exact (chain_bounds U s k (byPop fine) _ rs (representative q u)
      (fun d => test j (i.2+d)) (2^196) (fun d => by unfold test; split <;> norm_num)).2
  by_cases big : j < i.2
  · have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ big,zero_mul]
    rw [eq,propagate_mul,zero_mul,afterOne,if_pos (Or.inl big)]
    simp [bracket]
    positivity
  have eq : (fun d => test j (i.2+d)) = test (j-i.2) := by
    funext d
    simp only [test,show i.2+d = j ↔ d = j-i.2 by omega]
  have sz := rebuild_load _ hi
  have pop := population_load κ
  simp [load,Fin.sum_univ_four,rebuild] at sz pop
  unfold F
  simp only [eq,afterOne,or_iff_right big]
  unfold rebuild
  split
  next hz =>
    rw [hz]
    exact head_zero U s hk lq hq rs order _ _ _ (by omega) (by omega)
  next hz => exact head_suffix U s hk lq hq rs order _ (by omega) _ _ (by omega) (by omega)

end
end Pair54.Row.Live.Radix
