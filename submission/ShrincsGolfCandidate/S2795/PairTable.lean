import ShrincsGolfCandidate.S2795.PairSlots
import ShrincsGolfCandidate.S2795.PairProg
import ShrincsGolfCandidate.S2795.PairOld

/-!
# The kernel program computes the packed recursion (`Table.lean`)

`runK` is `run` from `Prog.lean` with a free continuation in place of the checksum `sum3`.
-/

namespace P512S

open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr pack_append pack_succ)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq forceL_eq mp mp_eq nth nth_eq
  nth_map cond_ble sum_range_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open P512

/-! ### Lists -/

theorem force3_eq (l : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : force3 l k = k l := forceL_eq force2_eq l k

/-- `f 0, ..., f (n - 1)`. -/
abbrev rl {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

theorem rl_succ {α : Type} (n : ℕ) (f : ℕ → α) : rl (n + 1) f = f 0 :: rl n fun i => f (i + 1) := by
  simp [rl, List.range_succ_eq_map, Function.comp_def]

theorem rl_congr {α : Type} {n m : ℕ} {f g : ℕ → α} (h : n = m) (hf : ∀ i < n, f i = g i) : rl n f = rl m g := by
  subst h; exact List.map_congr_left fun i hi => hf i (List.mem_range.mp hi)

theorem dt_rl : ∀ (n m : ℕ) (f g : ℕ → ℕ), n ≤ m → dt (rl n f) (rl m g) = ∑ i ∈ Finset.range n, f i * g i
  | 0, _, _, _, _ => rfl
  | n + 1, 0, _, _, h => absurd h (by omega)
  | n + 1, m + 1, f, g, h => by
    rw [rl_succ, rl_succ, Finset.sum_range_succ', add_comm, ← dt_rl n m _ _ (by omega)]; rfl

theorem tl_eq {α : Type} (l : List α) : tl l = l.tail := by cases l <;> rfl

theorem tk_rl {α : Type} : ∀ (n m : ℕ) (f : ℕ → α), n ≤ m → tk n (rl m f) = rl n f
  | 0, _, _, _ => rfl
  | n + 1, 0, _, h => absurd h (by omega)
  | n + 1, m + 1, f, h => by
    rw [rl_succ, rl_succ, ← tk_rl n m _ (by omega)]; rfl

theorem tl_rl {α : Type} (n : ℕ) (f : ℕ → α) : tl (rl (n + 1) f) = rl n fun i => f (i + 1) := by rw [rl_succ]; rfl

theorem dp_rl {α : Type} (f : ℕ → α) : ∀ (c n : ℕ), c ≤ n → dp c (rl n f) = rl (n - c) fun i => f (c + i)
  | 0, n, _ => rl_congr rfl fun i _ => by rw [Nat.zero_add]
  | c + 1, n, h => by
    have ih := dp_rl f c n (by omega)
    change tl (dp c (rl n f)) = _
    rw [ih, show n - c = n - (c + 1) + 1 by omega, tl_rl]
    exact rl_congr rfl fun i _ => by congr 1; omega

theorem tails_rl {α : Type} : ∀ (n m : ℕ) (f : ℕ → α), n ≤ m → tails n (rl m f) = rl n fun d => rl (m - d) fun i => f (d + i)
  | 0, _, _, _ => rfl
  | n + 1, 0, _, h => absurd h (by omega)
  | n + 1, m + 1, f, h => by
    change rl (m + 1) f :: tails n (tl (rl (m + 1) f)) = _
    rw [tl_rl, tails_rl n m _ (by omega)]
    refine Eq.trans ?_ (rl_succ n _).symm
    refine congrArg₂ List.cons ?_ ?_
    · exact rl_congr rfl fun i _ => by rw [Nat.zero_add]
    · exact rl_congr rfl fun d _ => rl_congr (by omega) fun i _ => by congr 1; omega

theorem app_eq {α : Type} (l m : List α) : app l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

theorem app_rl {α : Type} (a b : ℕ) (f g : ℕ → α) : app (rl a f) (rl b g) = rl (a + b) fun i => if i < a then f i else g (i - a) := by
  rw [app_eq, rl, rl, rl, List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => (if_pos (List.mem_range.mp hi)).symm
  · exact List.map_congr_left fun i _ => by simp

theorem mapF_eq {α γ : Type} (F : α → (γ → ℕ) → ℕ) (G : α → γ) (l : List α) (h : ∀ a ∈ l, ∀ k, F a k = k (G a)) :
    ∀ k, mapF F l k = k (l.map G) := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    refine (h a (by simp) _).trans ?_
    exact ih (fun b hb => h b (by simp [hb])) _

theorem cond8 (c : ℕ) (h : c ≤ 8) : cond (Nat.ble c 7) c 8 = c := by
  rw [cond_ble]; split_ifs <;> omega

/-! ### One round of the program -/

/-- The table `V` holds `X c b h` for all states with `c ≤ 8` and `c + b + h ≤ q`. -/
def Rep (q : ℕ) (V : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ c ≤ 8, c ≤ q → nth [] V c = rl (q - c + 1) fun b => rl (q - c - b + 1) (X c b)

/-- `K` has the shape of a local table. -/
def Shape (q : ℕ) (K : List (List (List ℕ))) (k : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s ≤ q, nth [] K s = rl (min s 8 + 1) fun c => rl (s + 1) (k s c)

/-- Inner binomial sum. -/
def LL (X : ℕ → ℕ → ℕ → ℕ) (o x j : ℕ) : ℕ := ∑ k ∈ Finset.range (o + 1), bw o k * X x j k

/-- One entry of the next table. -/
def nx (q : ℕ) (rd : ℕ → ℕ) (k X : ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) : ℕ :=
  rd (∑ x ∈ Finset.range (c + b + 1), k (c + b) c x * ∑ j ∈ Finset.range (h + 1), bw h j *
    LL X (q - (c + b) - h) (min x 8) (x + j - min x 8))

theorem binL_nth {q o : ℕ} (ho : o ≤ q) : nth [] (binL q) o = rl (o + 1) (bw o) := by
  unfold binL
  rw [mp_eq, nth_map [] _ (Nat.lt_succ_of_le ho), mp_eq]; rfl

theorem lay_nth {q o : ℕ} (ho : o ≤ q) {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) :
    lay q (binL q) V o = rl (min (q - o) 8 + 1) fun x => rl (q - o - x + 1) (LL X o x) := by
  unfold lay
  rw [mp_eq, cond_ble]
  refine rl_congr (show _ = min (q - o) 8 + 1 from ?_) fun x hx => ?_
  · simp only [Nat.sub_eq, Nat.succ_eq_add_one]; split_ifs <;> omega
  · have hx' : x ≤ 8 ∧ x ≤ q - o := by simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hx; split_ifs at hx <;> omega
    rw [hV x hx'.1 (by omega), tk_rl _ _ _ (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega), mp_eq, List.map_map,
      binL_nth ho]
    refine rl_congr (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega) fun j hj => ?_
    simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hj
    exact dt_rl _ _ _ _ (by omega)

theorem ext_eq {q o : ℕ} (X : ℕ → ℕ → ℕ → ℕ) :
    ext q o (rl (min (q - o) 8 + 1) fun x => rl (q - o - x + 1) (LL X o x)) =
      rl (q - o + 1) fun x => rl (q - o - x + 1) fun j => LL X o (min x 8) (x + j - min x 8) := by
  unfold ext
  rw [cond_ble]
  simp only [Nat.sub_eq]
  split_ifs with h
  · refine rl_congr (by omega) fun x hx => rl_congr rfl fun j _ => ?_
    have : min x 8 = x := by omega
    rw [this, Nat.add_sub_cancel_left]
  · have h8 : min (q - o) 8 = 8 := by omega
    rw [h8, nth_map [] _ (by omega), tk_rl _ _ _ (by omega), tails_rl _ _ _ (by omega), app_rl]
    refine rl_congr (by omega) fun x hx => ?_
    split_ifs with hx8
    · refine rl_congr rfl fun j _ => ?_
      have : min x 8 = x := by omega
      rw [this, Nat.add_sub_cancel_left]
    · refine rl_congr (by omega) fun j _ => ?_
      have : min x 8 = 8 := by omega
      rw [this]; congr 1; omega

theorem cell_eq {q s h : ℕ} (hs : s + h ≤ q) (rd : ℕ → ℕ) {K : List (List (List ℕ))} {k : ℕ → ℕ → ℕ → ℕ} (hK : Shape q K k)
    (X : ℕ → ℕ → ℕ → ℕ) (k1 : List ℕ → ℕ) :
    cell (binL q) rd (nth [] K s) s h (rl (s + h + 1) fun x => rl (s + h - x + 1) fun j =>
        LL X (q - s - h) (min x 8) (x + j - min x 8)) k1 =
      k1 (rl (min s 8 + 1) fun c => rd (∑ x ∈ Finset.range (s + 1), k s c x * ∑ j ∈ Finset.range (h + 1), bw h j *
        LL X (q - s - h) (min x 8) (x + j - min x 8))) := by
  unfold cell
  rw [force1_eq, force1_eq, tk_rl _ _ _ (by simp only [Nat.succ_eq_add_one]; omega), mp_eq, mp_eq, List.map_map,
    hK s (by omega), List.map_map, binL_nth (by omega)]
  congr 1
  refine rl_congr rfl fun c _ => ?_
  refine congrArg rd ?_
  have e : ((fun l => dt (rl (h + 1) (bw h)) l) ∘ fun x => rl (s + h - x + 1) fun j =>
      LL X (q - s - h) (min x 8) (x + j - min x 8)) = fun x => dt (rl (h + 1) (bw h)) (rl (s + h - x + 1) fun j =>
      LL X (q - s - h) (min x 8) (x + j - min x 8)) := rfl
  rw [e]
  refine (dt_rl (s + 1) (s + 1) _ _ le_rfl).trans (Finset.sum_congr rfl fun x hx => ?_)
  rw [Finset.mem_range] at hx
  rw [dt_rl _ _ _ _ (by omega)]

/-- **One round of the program.** -/
theorem rnd_eq {q : ℕ} (rd : ℕ → ℕ) {K V : List (List (List ℕ))} {k X : ℕ → ℕ → ℕ → ℕ} (hK : Shape q K k)
    (hV : Rep q V X) : ∃ V', Rep q V' (nx q rd k X) ∧ ∀ k1, rnd q (binL q) rd K V k1 = k1 V' := by
  let R : ℕ → ℕ → List ℕ := fun s h => rl (min s 8 + 1) fun c => rd (∑ x ∈ Finset.range (s + 1), k s c x *
    ∑ j ∈ Finset.range (h + 1), bw h j * LL X (q - s - h) (min x 8) (x + j - min x 8))
  let WW : List (List (List ℕ)) := rl (q + 1) fun s => rl (q - s + 1) fun h => R s h
  refine ⟨mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9), ?_, fun k1 => ?_⟩
  · intro c hc hcq
    rw [mp_eq, nth_map [] _ (by omega), mp_eq, dp_rl _ _ _ (by omega), List.map_map]
    refine rl_congr (by omega) fun b hb => ?_
    refine (mp_eq _ _).trans ?_
    rw [List.map_map]
    refine rl_congr (by omega) fun h _ => ?_
    exact nth_map 0 _ (by omega)
  · unfold rnd
    rw [force3_eq]
    have h1 : ∀ k2, mapF (fun s k1 => mapF (fun h k2 => cell (binL q) rd (nth [] K s) s h (ext q (Nat.sub (Nat.sub q s) h)
        (nth [] (mp (lay q (binL q) V) (List.range (Nat.succ q))) (Nat.sub (Nat.sub q s) h))) fun r => k2 r)
        (List.range (Nat.succ (Nat.sub q s))) k1) (List.range (Nat.succ q)) k2 = k2 WW := fun k2 => by
      refine mapF_eq _ (fun s => rl (q - s + 1) fun h => R s h) _ (fun s hs k3 => ?_) k2
      refine mapF_eq _ (R s) _ (fun h hh k4 => ?_) k3
      have hs' := List.mem_range.mp hs
      have hh' := List.mem_range.mp hh
      simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hs' hh' ⊢
      rw [mp_eq, nth_map [] _ (by omega), lay_nth (by omega) hV, ext_eq]
      have e : q - (q - s - h) = s + h := by omega
      rw [e]
      exact cell_eq (by omega) rd hK X _
    rw [h1, force3_eq]

/-! ### All rounds -/

/-- `iter` with a free continuation. -/
noncomputable def iterK (k : List (List (List ℕ)) → ℕ) (q : ℕ) (bins : List (List ℕ)) (rd : ℕ → ℕ) (K : List (List (List ℕ)))
    (n : ℕ) : List (List (List ℕ)) → ℕ :=
  Nat.rec (motive := fun _ => List (List (List ℕ)) → ℕ) k (fun _ ih V => rnd q bins rd K V ih) n

/-- `run` with a free continuation. -/
noncomputable def runK (k : List (List (List ℕ)) → ℕ) (p W J q n : ℕ) (T : List ℕ) (K : List (List (List ℕ))) : ℕ :=
  force (Nat.pow 2 (Nat.mul W J)) fun X => force (Nat.pow 2 (Nat.add (Nat.mul 3 q) 24)) fun sh =>
  force (Nat.mul (ones W (Nat.add J p)) (Nat.sub sh 1)) fun rn =>
  force (Nat.mul (ones W (Nat.add J p)) (Nat.sub (Nat.pow 2 (Nat.sub W (Nat.add (Nat.mul 3 q) 24))) 1)) fun ms =>
  force (Nat.sub (Nat.pow 2 W) 1) fun B => force2 (binL q) fun bins => force3 (init q T) fun V =>
  iterK k q bins (Nat.rec (rdA X rn sh ms) (fun _ _ => rdB X B rn sh ms) p) K n V

theorem run_eq (p W J q n : ℕ) (T : List ℕ) (K : List (List (List ℕ))) : run p W J q n T K = runK sum3 p W J q n T K := rfl

/-- The rounding function of `run`. -/
noncomputable def rdP (p W J q : ℕ) : ℕ → ℕ :=
  Nat.rec (rdA (2 ^ (W * J)) (ones W (J + p) * (2 ^ (3 * q + 24) - 1)) (2 ^ (3 * q + 24)) (ones W (J + p) * (2 ^ (W - (3 * q + 24)) - 1)))
    (fun _ _ => rdB (2 ^ (W * J)) (2 ^ W - 1) (ones W (J + p) * (2 ^ (3 * q + 24) - 1)) (2 ^ (3 * q + 24))
      (ones W (J + p) * (2 ^ (W - (3 * q + 24)) - 1))) p

theorem runK_eq (k : List (List (List ℕ)) → ℕ) (p W J q n : ℕ) (T : List ℕ) (K : List (List (List ℕ))) :
    runK k p W J q n T K = iterK k q (binL q) (rdP p W J q) K n (init q T) := by
  unfold runK
  simp only [force_eq, force2_eq, force3_eq]
  rfl

theorem init_rep (q : ℕ) (T : List ℕ) : Rep q (init q T) fun c _ _ => nth 0 T c := by
  intro c hc hcq
  unfold init
  rw [mp_eq, nth_map [] _ (by omega), mp_eq, cond8 c hc]
  exact rl_congr rfl fun b _ => by simp [rl]

/-- The rounding of one entry is the slotwise `cdv` of the recursion. -/
theorem rdP_eq {p W J D q M : ℕ} (hp : p ≤ 1) (hs : 3 * q + 24 ≤ W) {w U : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : MassK q D w)
    (hU : Mass q (J + p) U M) (hM : (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * M + 2 ^ (3 * q + 24) < 2 ^ W) {c b h : ℕ} (hc : c ≤ 8)
    (hq : c + b + h ≤ q) : rdP p W J q (ent W (J + p) D q w U c b h) =
      pack W (J + p) fun i => cdv (stp J (J + p) D q w U c b h i) (3 * q + 24) := by
  have hW : 0 < W := by omega
  have hN : J + p + D ≤ J + (D + 1) := by omega
  rw [ent_eq hN]
  have hz : (∑ i ∈ Finset.range (J + (D + 1)), slt (J + p) D q w U c b h i) + 2 ^ (3 * q + 24) < 2 ^ W :=
    lt_of_le_of_lt (Nat.add_le_add_right ((slt_sum hN q w U c b h).trans_le (trm_mass hw hU hc hq)) _) hM
  have r := round_slots hs hz
  have on : ∀ n a, ones W n * a = pack W n fun _ => a := fun n a => by
    change ShrincsGolfCandidate.M167_2832.SplitPack.ones W n * a = _
    rw [ShrincsGolfCandidate.M167_2832.SplitPack.ones_eq hW, ShrincsGolfCandidate.M167_2832.SplitPack.pack_mul]
    simp
  simp only [fold_slt hN] at r
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h0
  · subst h0
    refine Eq.trans ?_ r.1
    change Nat.land (Nat.div (Nat.add (Nat.mod _ _) _) _) _ = _
    rw [on, on, pow_mul]; rfl
  · subst h0
    refine Eq.trans ?_ r.2
    change Nat.land (Nat.div (Nat.add (Nat.add (Nat.mod _ _) (Nat.mul _ (Nat.mod (Nat.div _ _) _))) _) _) _ = _
    rw [on, on, pow_mul]; rfl

/-- **All rounds**: the program's table after `n` rounds packs the recursion `itU`. -/
theorem iterK_eq {p W J D q E : ℕ} (hp : p ≤ 1) (hs : 3 * q + 24 ≤ W) {w : ℕ → ℕ → ℕ → ℕ → ℕ} {K : List (List (List ℕ))}
    (hK : Shape q K fun s c x => pack W (D + 1) (w s c x)) (hw : MassK q D w) {T : ℕ → ℕ → ℕ}
    (hT : ∀ c ≤ 8, ∑ i ∈ Finset.range (J + p), T c i ≤ 2 ^ E) {N : ℕ}
    (hM : (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * mN (J + p) E N + 2 ^ (3 * q + 24) < 2 ^ W) :
    ∀ n j, j + n ≤ N → ∀ V, Rep q V (fun c b h => pack W (J + p) (itU J (J + p) D q w T j c b h)) →
      ∃ V', Rep q V' (fun c b h => pack W (J + p) (itU J (J + p) D q w T (j + n) c b h)) ∧
        ∀ k, iterK k q (binL q) (rdP p W J q) K n V = k V'
  | 0, j, _, V, hV => ⟨V, hV, fun _ => rfl⟩
  | n + 1, j, hj, V, hV => by
    obtain ⟨V1, h1, h2⟩ := rnd_eq (rdP p W J q) hK hV
    have h3 : Rep q V1 fun c b h => pack W (J + p) (itU J (J + p) D q w T (j + 1) c b h) := by
      intro c hc hcq
      rw [h1 c hc hcq]
      refine rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
      refine rdP_eq (M := mN (J + p) E j) hp hs hw (mass_itU hw hT j) (lt_of_le_of_lt ?_ hM) hc (by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (mN_le _ _ (by omega))) _
    obtain ⟨V', h4, h5⟩ := iterK_eq hp hs hK hw hT hM n (j + 1) (by omega) V1 h3
    refine ⟨V', ?_, fun k => (h2 _).trans (h5 k)⟩
    rw [show j + (n + 1) = j + 1 + n by omega]; exact h4

end P512S
