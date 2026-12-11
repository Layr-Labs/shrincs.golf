import ShrincsGolfCandidate.S2795.PathStep
import ShrincsGolfCandidate.S2795.PathProg
/-! # The program of one 16-leaf round as a formula (`PathRnd.lean`) -/
set_option maxRecDepth 10000
namespace P512E
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq forceL_eq nth nth_eq nth_map mp mp_eq cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open P512 (dt tl tk app dp ones mapF)
open P512S (rl rl_succ rl_congr dt_rl tk_rl app_rl force3_eq)

theorem tb_rl {α : Type} (n : ℕ) (f : ℕ → α) : tb n f = rl n f := mp_eq _ _
theorem mp_rl {α β : Type} (g : α → β) (n : ℕ) (f : ℕ → α) : mp g (rl n f) = rl n fun i => g (f i) := by rw [mp_eq, rl, List.map_map]; rfl
theorem nth_rl {α : Type} (d : α) (f : ℕ → α) {n i : ℕ} (h : i < n) : nth d (rl n f) i = f i := nth_map d f h
theorem nth_out {α : Type} (d : α) (l : List α) {i : ℕ} (h : l.length ≤ i) : nth d l i = d := by rw [nth_eq]; simp [List.getD, h]
theorem nth_rl0 (f : ℕ → ℕ) (n i : ℕ) : nth 0 (rl n f) i = if i < n then f i else 0 := by
  split_ifs with h
  · exact nth_rl 0 f h
  · exact nth_out 0 _ (by simp [rl]; omega)
theorem rl_zero {α : Type} (f : ℕ → α) : rl 0 f = [] := rfl
theorem force4_eq (l : List (List (List (List ℕ)))) (k) : force4 l k = k l := forceL_eq force3_eq l k
theorem c9_eq (n : ℕ) : c9 n = min n 8 + 1 := by unfold c9; rw [cond_ble]; split_ifs <;> omega

theorem z2_rl (c0 c1 : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), z2 c0 c1 (rl (n + 1) f) = rl n fun k => c0 * f k + c1 * f (k + 1)
  | 0, f => rfl
  | n + 1, f => by
    have ih := z2_rl c0 c1 n fun k => f (k + 1)
    rw [rl_succ (n + 1), rl_succ n, rl_succ n fun k => c0 * f k + c1 * f (k + 1), ← ih, rl_succ n fun k => f (k + 1)]; rfl
theorem z3_rl (r pe : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), z3 r pe (rl (n + 1) f) (rl n g) = rl n fun k => r * f k + pe * f (k + 1) + g k
  | 0, f, g => rfl
  | n + 1, f, g => by
    have ih := z3_rl r pe n (fun k => f (k + 1)) fun k => g (k + 1)
    rw [rl_succ (n + 1), rl_succ n, rl_succ n g, rl_succ n fun k => r * f k + pe * f (k + 1) + g k, ← ih, rl_succ n fun k => f (k + 1)]; rfl
theorem nb_rl (r pe : ℕ) : ∀ (n : ℕ) (F : ℕ → ℕ → ℕ), nb r pe (rl (n + 1) fun j => rl (n - j + 1) (F j)) = rl n fun j => rl (n - 1 - j + 1) (TP 1 pe r F j)
  | 0, F => rfl
  | n + 1, F => by
    have e : (rl (n + 1) fun j => rl (n + 1 - (j + 1) + 1) (F (j + 1))) = rl (n + 1) fun j => rl (n - j + 1) (F (j + 1)) := rl_congr rfl fun j _ => by rw [Nat.add_sub_add_right]
    have ih := nb_rl r pe n fun j => F (j + 1)
    have z := z3_rl r pe (n + 1) (F 0) (F 1)
    have h1 : nb r pe (rl (n + 1 + 1) fun j => rl (n + 1 - j + 1) (F j)) = z3 r pe (rl (n + 1 + 1) (F 0)) (rl (n + 1) (F 1)) :: nb r pe (rl (n + 1) fun j => rl (n - j + 1) (F (j + 1))) := by
      rw [rl_succ (n + 1), e, rl_succ n]; rfl
    rw [h1, ih, z]
    refine Eq.trans ?_ (rl_succ n _).symm
    refine congrArg₂ List.cons ?_ (rl_congr rfl fun j hj => ?_)
    · exact rl_congr rfl fun k _ => by simp only [TP]; ring
    · have : n - 1 - j + 1 = n + 1 - 1 - (j + 1) + 1 := by omega
      rw [this]; rfl

theorem rowsT_rl (s : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : rowsT s (rl (min s 8 + 1) fun x => rl (s - x + 1) fun j => rl (s - x - j + 1) (F x j)) =
    rl (s + 1) fun x => rl (s - x + 1) (F (min x 8) (x - min x 8)) := by
  unfold rowsT
  rw [cond_ble]
  split_ifs with h
  · rw [mp_rl]
    refine rl_congr (by omega) fun x hx => ?_
    rw [nth_rl [] _ (by omega), show min x 8 = x by omega, Nat.sub_self]; rfl
  · have h8 : min s 8 = 8 := by omega
    rw [h8, tk_rl _ _ _ (by omega), nth_rl [] _ (by omega), mp_rl, app_rl]
    refine rl_congr (by omega) fun x hx => ?_
    split_ifs with hx8
    · rw [nth_rl [] _ (by omega), show min x 8 = x by omega, Nat.sub_self]; rfl
    · rw [show min x 8 = 8 by omega]; exact rl_congr (by omega) fun _ _ => rfl

theorem dt2_rl : ∀ (n : ℕ) (a b : ℕ → List ℕ), dt2 (rl n a) (rl n b) = ∑ x ∈ Finset.range n, dt (a x) (b x)
  | 0, _, _ => rfl
  | n + 1, a, b => by rw [rl_succ, rl_succ, Finset.sum_range_succ', add_comm, ← dt2_rl n]; rfl

/-- Shape of a local law: `κ s c x e`, `m s` rows at group load `s`. -/
def KSh (q : ℕ) (m : ℕ → ℕ) (K : List (List (List (List ℕ)))) (κ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s ≤ q, nth [] K s = rl (m s) fun c => rl (s + 1) fun x => rl (s - x + 1) (κ s c x)
/-- One cell. -/
def clv (rd : ℕ → ℕ) (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (T : ℕ → ℕ → ℕ) (s c : ℕ) : ℕ := rd (∑ x ∈ Finset.range (s + 1), ∑ e ∈ Finset.range (s - x + 1), κ s c x e * T x e)

theorem cel_eq {q : ℕ} {m : ℕ → ℕ} {K : List (List (List (List ℕ)))} {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hK : KSh q m K κ) (rd : ℕ → ℕ) {s : ℕ} (hs : s ≤ q) (T : ℕ → ℕ → ℕ) (k : List ℕ → ℕ) :
    cel rd K s (rl (s + 1) fun x => rl (s - x + 1) (T x)) k = k (rl (m s) (clv rd κ T s)) := by
  unfold cel
  rw [force1_eq, hK s hs, mp_rl]
  congr 1
  refine rl_congr rfl fun c _ => ?_
  rw [dt2_rl]
  exact congrArg rd (Finset.sum_congr rfl fun x _ => dt_rl _ _ _ _ le_rfl)

/-- Others act on the second count only. -/
theorem lpO_eq {q : ℕ} {m : ℕ → ℕ} {K : List (List (List (List ℕ)))} {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hK : KSh q m K κ) (rd : ℕ → ℕ) (c0 c1 : ℕ) : ∀ (s : ℕ), s ≤ q → ∀ (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ) (k : List (List ℕ) → ℕ),
    lpO rd c0 c1 K s (rl (s + 1) fun x => rl (s - x + 1) (f x (g x))) k = k (rl (s + 1) fun o => rl (m (s - o)) (clv rd κ (fun x => ((TP 0 c1 c0)^[o] (f x)) (g x)) (s - o)))
  | 0, _, f, g, k => cel_eq hK rd (Nat.zero_le q) (fun x => f x (g x)) _
  | s + 1, hs, f, g, k => by
    have h1 : mp (z2 c0 c1) (tk (Nat.succ s) (rl (s + 1 + 1) fun x => rl (s + 1 - x + 1) (f x (g x)))) = rl (s + 1) fun x => rl (s - x + 1) (TP 0 c1 c0 (f x) (g x)) := by
      rw [tk_rl _ _ _ (Nat.le_succ _), mp_rl]
      refine rl_congr rfl fun x hx => ?_
      rw [show s + 1 - x + 1 = s - x + 1 + 1 by omega, z2_rl]
      exact rl_congr rfl fun j _ => by simp only [TP]; ring
    have h2 : lpO rd c0 c1 K (s + 1) (rl (s + 1 + 1) fun x => rl (s + 1 - x + 1) (f x (g x))) k = cel rd K (Nat.succ s) (rl (s + 1 + 1) fun x => rl (s + 1 - x + 1) (f x (g x))) fun a =>
      force2 (mp (z2 c0 c1) (tk (Nat.succ s) (rl (s + 1 + 1) fun x => rl (s + 1 - x + 1) (f x (g x))))) fun t' => lpO rd c0 c1 K s t' fun l => k (a :: l) := rfl
    rw [h2, cel_eq hK rd hs fun x => f x (g x), force2_eq, h1, lpO_eq hK rd c0 c1 s (by omega) (fun x => TP 0 c1 c0 (f x)) g, rl_succ (s + 1)]
    refine congrArg k (congrArg₂ List.cons rfl ?_)
    refine rl_congr rfl fun o _ => ?_
    rw [Nat.add_sub_add_right]; rfl

theorem lpH_eq {q : ℕ} {m : ℕ → ℕ} {K : List (List (List (List ℕ)))} {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hK : KSh q m K κ) (rd : ℕ → ℕ) (c0 c1 r pe : ℕ) : ∀ (B : ℕ), B ≤ q → ∀ (F : ℕ → ℕ → ℕ → ℕ) (k : List (List (List ℕ)) → ℕ),
    lpH rd c0 c1 r pe K B (rl (min B 8 + 1) fun x => rl (B - x + 1) fun j => rl (B - x - j + 1) (F x j)) k =
      k (rl (B + 1) fun h => rl (B - h + 1) fun o => rl (m (B - h - o)) (clv rd κ (fun x => ((TP 0 c1 c0)^[o] ((TP 1 pe r)^[h] (F (min x 8)))) (x - min x 8)) (B - h - o)))
  | 0, _, F, k => by
    have h2 : lpH rd c0 c1 r pe K 0 (rl (min 0 8 + 1) fun x => rl (0 - x + 1) fun j => rl (0 - x - j + 1) (F x j)) k = lpO rd c0 c1 K 0 (rowsT 0 (rl (min 0 8 + 1) fun x => rl (0 - x + 1) fun j => rl (0 - x - j + 1) (F x j))) fun a => k [a] := rfl
    rw [h2, rowsT_rl, lpO_eq hK rd c0 c1 0 (Nat.zero_le q) (fun x => F (min x 8)) fun x => x - min x 8]; rfl
  | B + 1, hB, F, k => by
    have h1 : mp (nb r pe) (tk (c9 B) (rl (min (B + 1) 8 + 1) fun x => rl (B + 1 - x + 1) fun j => rl (B + 1 - x - j + 1) (F x j))) =
        rl (min B 8 + 1) fun x => rl (B - x + 1) fun j => rl (B - x - j + 1) (TP 1 pe r (F x) j) := by
      rw [c9_eq, tk_rl _ _ _ (by omega), mp_rl]
      refine rl_congr rfl fun x hx => ?_
      rw [show B + 1 - x = B - x + 1 by omega, nb_rl]
      exact rl_congr rfl fun j _ => rl_congr (by omega) fun _ _ => rfl
    have h2 : ∀ f, lpH rd c0 c1 r pe K (B + 1) f k = lpO rd c0 c1 K (Nat.succ B) (rowsT (Nat.succ B) f) fun a =>
      force3 (mp (nb r pe) (tk (c9 B) f)) fun f' => lpH rd c0 c1 r pe K B f' fun l => k (a :: l) := fun _ => rfl
    rw [h2, rowsT_rl, lpO_eq hK rd c0 c1 (B + 1) hB (fun x => F (min x 8)) fun x => x - min x 8, force3_eq, h1, lpH_eq hK rd c0 c1 r pe B (by omega) (fun x => TP 1 pe r (F x))]
    refine congrArg k ?_
    refine Eq.trans ?_ (rl_succ (B + 1) _).symm
    refine congrArg₂ List.cons rfl ?_
    refine rl_congr rfl fun h _ => ?_
    rw [Nat.add_sub_add_right]; rfl

/-- The table `V[c][b][h]` holds `X c b h`. -/
def RepE (q : ℕ) (V : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) : Prop := V = rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) (X c b)
/-- New entry from group load `s`, row `c`, `h` more in the low-bit class, `o` others. -/
def newE (rd : ℕ → ℕ) (t : ℕ) (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (s c h o : ℕ) : ℕ := clv rd κ (fun x => TT2 t h o (X (min x 8)) (x - min x 8)) s c

/-- **One round of the program**: `[h][o]` lists the new entries at group load `q - h - o`. -/
theorem rndE_eq {q : ℕ} {m : ℕ → ℕ} {K : List (List (List (List ℕ)))} {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hK : KSh q m K κ) (rd : ℕ → ℕ) (t : ℕ) {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : RepE q V X)
    (k : List (List (List ℕ)) → ℕ) : rndE rd q (15 - t) (1 + t) (15 - t) t K V k = k (rl (q + 1) fun h => rl (q - h + 1) fun o => rl (m (q - h - o)) fun c => newE rd t κ X (q - h - o) c h o) := by
  unfold rndE
  rw [hV, lpH_eq hK rd _ _ _ _ q le_rfl X]
  congr 1
  refine rl_congr rfl fun h _ => rl_congr rfl fun o _ => rl_congr rfl fun c _ => ?_
  unfold newE TT2
  congr 1
  funext x
  rw [((TP_comm 0 (1 + t) (15 - t) 1 t (15 - t)).iterate_iterate o h).eq]

theorem arr_rep {q : ℕ} (Y : ℕ → ℕ → ℕ → ℕ → ℕ) : RepE q (arr q (rl (q + 1) fun h => rl (q - h + 1) fun o => rl (min (q - h - o) 8 + 1) fun c => Y (q - h - o) c h o)) fun c b h => Y (c + b) c h (q - (c + b) - h) := by
  unfold RepE arr
  rw [tb_rl, c9_eq]
  refine rl_congr rfl fun c hc => ?_
  rw [tb_rl]
  refine rl_congr (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]) fun b hb => ?_
  rw [tb_rl]
  simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hb ⊢
  refine rl_congr rfl fun h hh => ?_
  rw [nth_rl [] _ (by omega), nth_rl [] _ (by omega), nth_rl 0 _ (by omega)]
  congr 1 <;> omega
end P512E
