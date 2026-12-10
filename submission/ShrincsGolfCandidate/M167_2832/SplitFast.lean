import ShrincsGolfCandidate.M167_2832.SplitPacked
import ShrincsGolfCandidate.M167_2832.SplitProg

/-!
# Heavy-path split: the program that the kernel runs (`SplitFast.lean`)

`runF` evaluates the packed DP on lists. `force`, `force1`, `force2` make the kernel evaluate a value before it is used;
they return their argument unchanged. `run_sound` links the result to `meanCost`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitFast

set_option exponentiation.threshold 1000

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR tvL1_256 tvL2_256 loc1GL256 loc2GL256)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw
open ShrincsGolfCandidate.M167_2832.SplitStep
open ShrincsGolfCandidate.M167_2832.SplitPath
open ShrincsGolfCandidate.M167_2832.SplitPack
open ShrincsGolfCandidate.M167_2832.SplitDP

/-! ### Lists for the kernel -/

theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by
  unfold force; cases Nat.ble n 0 <;> rfl

theorem forceL_eq {α β : Type} {F : α → (α → β) → β} (hF : ∀ a k, F a k = k a) (l : List α) :
    ∀ k, forceL F l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; exact (hF a _).trans (ih _)

theorem force1_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : force1 l k = k l := forceL_eq force_eq l k
theorem force2_eq {β : Type} (l : List (List ℕ)) (k : List (List ℕ) → β) : force2 l k = k l :=
  forceL_eq force1_eq l k

theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

theorem nth_eq {α : Type} (d : α) (l : List α) : ∀ n, nth d l n = l.getD n d := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; cases n with
    | zero => rfl
    | succ n => exact (ih n).trans (by simp)

theorem nth_map {α : Type} (d : α) (f : ℕ → α) {n i : ℕ} (h : i < n) : nth d ((List.range n).map f) i = f i := by
  rw [nth_eq]; simp [List.getD, h]

theorem dot_map (f g : ℕ → ℕ) (l : List ℕ) : ∀ s, dot (l.map f) (l.map g) s = s + (l.map fun i => f i * g i).sum := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; exact (force_eq _ _).trans ((ih _).trans (by simp [add_assoc]))

theorem sum_range_map (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Rows `0 .. n - 1` with eight entries. -/
def mat (n : ℕ) (F : ℕ → ℕ → ℕ) : List (List ℕ) := (List.range n).map fun a => (List.range 8).map (F a)

theorem zip15_map (f g : ℕ → ℕ) (l : List ℕ) : zip15 (l.map f) (l.map g) = l.map fun i => f i + 15 * g i := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a + 15 * g a)) ih

theorem layer_map (F : ℕ → ℕ → ℕ) : ∀ (n s : ℕ),
    layer ((List.range' s (n + 1)).map fun a => (List.range 8).map (F a)) =
      (List.range' s n).map fun a => (List.range 8).map fun m => F (a + 1) m + 15 * F a m
  | 0, s => rfl
  | n + 1, s => by
    have ih := layer_map F n (s + 1)
    rw [List.range'_succ (s := s) (n := n + 1), List.range'_succ (s := s) (n := n), List.map_cons, List.map_cons, ← ih,
      ← zip15_map (F (s + 1)) (F s)]
    rw [List.range'_succ (s := s + 1) (n := n), List.map_cons]
    rfl

theorem layer_mat (n : ℕ) (F : ℕ → ℕ → ℕ) : layer (mat (n + 1) F) = mat n fun a m => F (a + 1) m + 15 * F a m := by
  unfold mat; rw [List.range_eq_range' (n := n + 1), List.range_eq_range' (n := n)]; exact layer_map F n 0

theorem pick_mat (n : ℕ) (F : ℕ → ℕ → ℕ) : pick (mat n F) = (List.range n).map fun j => F j (min j 7) := by
  have h : ∀ (n s : ℕ), (List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun a _ ih j => nth 0 a (cond (Nat.ble j 7) j 7) :: ih (Nat.succ j))
      ((List.range' s n).map fun a => (List.range 8).map (F a)) s : List ℕ) =
      (List.range' s n).map fun j => F j (min j 7) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [List.range'_succ, List.map_cons, List.map_cons, ← ih (s + 1)]
      refine congrArg₂ List.cons ?_ rfl
      have hc : cond (Nat.ble s 7) s 7 = min s 7 := by
        rcases Nat.lt_or_ge 7 s with h | h
        · rw [min_eq_right h.le, show Nat.ble s 7 = false by
            rw [← Bool.not_eq_true, Nat.ble_eq]; omega]; rfl
        · rw [min_eq_left h, Nat.ble_eq.mpr h]; rfl
      rw [hc, nth_map 0 _ (by omega)]
  unfold pick mat; rw [List.range_eq_range' (n := n)]; exact h n 0

theorem packL_map : ∀ (n : ℕ) (f : ℕ → ℕ), packL ((List.range n).map f) = pack 320 n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pack_succ, ← packL_map n]; rfl

/-! ### One round -/

structure COK (e : ℕ → ℕ) (q : ℕ) (c : Cst) : Prop where
  sh : c.sh = 2 ^ (77 + 4 * q)
  rn : c.rn = pack 320 480 fun _ => 2 ^ (77 + 4 * q) - 1
  ms : c.ms = pack 320 480 fun _ => 2 ^ (320 - (77 + 4 * q)) - 1
  lw : c.lw = (2 ^ 320) ^ 480
  lo : c.lo = (2 ^ 320) ^ 220
  ex : c.ex = pack 320 220 fun j => e (480 + j)
  rx : c.rx = pack 320 220 fun _ => 2 ^ 32 - 1
  mx : c.mx = pack 320 220 fun _ => 2 ^ (320 - 32) - 1

theorem rdF_eq {e : ℕ → ℕ} {q : ℕ} {c : Cst} (h : COK e q c) (s d : ℕ) : rdF c s d = rdS e q s d := by
  unfold rdS
  rw [← h.rn, ← h.ms, ← h.lw, ← h.lo, ← h.ex, ← h.rx, ← h.mx, ← h.sh]
  rfl

/-- Packed value rows of the next state. -/
def nX (K : ℕ → ℕ → ℕ → ℕ) (e : ℕ → ℕ) (q : ℕ) (X D' : ℕ → ℕ → ℕ) (z m : ℕ) : ℕ :=
  if m ≤ z then rdS e q (∑ j ∈ Finset.range (z + 1), K z m j * ESN (q - z) (fun n => X n (min j 7)) j) (D' z m) else 0

/-- `T` lists `K z m j`. -/
def TOK (q : ℕ) (T : List (List (List ℕ))) (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ z ≤ q, ∀ m ≤ 7, m ≤ z → nth [] (nth [] T z) m = (List.range (z + 1)).map (K z m)

theorem cond_ble {α : Type} (m z : ℕ) (a b : α) : cond (Nat.ble m z) a b = if m ≤ z then a else b := by
  by_cases h : m ≤ z
  · rw [if_pos h, Nat.ble_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.ble m z = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

theorem loop_eq {c : Cst} {e : ℕ → ℕ} {q : ℕ} (hc : COK e q c) {is0 : Bool} {T T2 : List (List (List ℕ))}
    {K : ℕ → ℕ → ℕ → ℕ} (hT : TOK q T K) (hT2 : TOK q T2 (k2Entry is0)) (X D : ℕ → ℕ → ℕ)
    (k : List (List ℕ) → List (List ℕ) → ℕ) : ∀ n ≤ q + 1, ∀ ox od,
    loop c q T T2 k n (mat n fun a m => ESN (q + 1 - n) (fun i => X i m) a)
      (mat n fun a m => ESN (q + 1 - n) (fun i => D i m) a) ox od =
    k ((mat n (nX K e q X (nD is0 q D))) ++ ox) ((mat n (nD is0 q D)) ++ od) := by
  intro n
  induction n with
  | zero => intro _ ox od; rfl
  | succ z ih =>
    intro hz ox od
    have hq : q + 1 - (z + 1) = q - z := by omega
    have hq2 : q + 1 - z = q - z + 1 := by omega
    have hrD : rowD q T2 z (pick (mat (z + 1) fun a m => ESN (q - z) (fun i => D i m) a)) =
        (List.range 8).map (nD is0 q D z) := by
      unfold rowD
      rw [mp_eq]
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm
      rw [cond_ble, nD]
      split_ifs with h
      · rw [hT2 z (by omega) m (by omega) h, pick_mat, dot_map, zero_add, sum_range_map]
      · rfl
    have hrX : rowX c T z (pick (mat (z + 1) fun a m => ESN (q - z) (fun i => X i m) a)) ((List.range 8).map (nD is0 q D z)) =
        (List.range 8).map (nX K e q X (nD is0 q D) z) := by
      unfold rowX
      rw [mp_eq]
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm
      rw [cond_ble, nX]
      split_ifs with h
      · rw [hT z (by omega) m (by omega) h, pick_mat, dot_map, zero_add, sum_range_map, nth_map 0 _ hm, rdF_eq hc]
      · rfl
    have hl : ∀ Y : ℕ → ℕ → ℕ, layer (mat (z + 1) fun a m => ESN (q - z) (fun i => Y i m) a) =
        mat z fun a m => ESN (q + 1 - z) (fun i => Y i m) a := fun Y => by
      rw [layer_mat, hq2]; simp only [ESN_succ]
    rw [hq]
    refine (force1_eq _ _).trans ((force1_eq _ _).trans ((force1_eq _ _).trans ((force1_eq _ _).trans
      ((force2_eq _ _).trans ((force2_eq _ _).trans ?_)))))
    rw [hrD, hrX, hl X, hl D]
    refine (ih (by omega) _ _).trans ?_
    congr 1 <;> simp [mat, List.range_succ]

/-! ### The whole run -/

/-- What the state lists hold after some rounds. -/
structure RunOK (q : ℕ) (F : (Fin q → Owner) → Owner → ℚ → ℚ) (X D : List (List ℕ)) : Prop where
  ex : ∃ V : ℕ → ℕ → ℕ → ℕ, ∃ Dn : ℕ → ℕ → ℕ, StOK F V Dn ∧ (∀ n m s, V n m s ≤ 2 ^ 160) ∧ (∀ n m, Dn n m ≤ 2 ^ 160) ∧
    X = mat (q + 1) (fun n m => pack 320 700 (V n m)) ∧ D = mat (q + 1) Dn

theorem mat_congr {n : ℕ} {F G : ℕ → ℕ → ℕ} (h : ∀ a < n, ∀ m < 8, F a m = G a m) : mat n F = mat n G :=
  List.map_congr_left fun a ha => List.map_congr_left fun m hm => h a (List.mem_range.mp ha) m (List.mem_range.mp hm)

/-- **One round of the program.** -/
theorem loop_ok {is0 : Bool} {Rk : Type} [Fintype Rk] [Nonempty Rk]
    {word : Rk → ValidCW (if is0 then shape0 else shapeM)} (hloc : PairLocal is0 word) {q : ℕ} (hq : q ≤ 20)
    {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : WOK is0 word q w) {e : ℕ → ℕ} (he : EOK e) {c : Cst} (hc : COK e q c)
    {T T2 : List (List (List ℕ))} (hT : TOK q T (PK w)) (hT2 : TOK q T2 (k2Entry is0))
    {F : (Fin q → Owner) → Owner → ℚ → ℚ} {X D : List (List ℕ)} (h : RunOK q F X D)
    (k : List (List ℕ) → List (List ℕ) → ℕ) :
    ∃ X' D', RunOK q (roundG is0 word F) X' D' ∧ loop c q T T2 k (Nat.succ q) X D [] [] = k X' D' := by
  obtain ⟨V, Dn, hst, hV, hD, rfl, rfl⟩ := h
  have hE : ∀ Y : ℕ → ℕ → ℕ, (mat (q + 1) fun a m => ESN (q + 1 - (q + 1)) (fun i => Y i m) a) = mat (q + 1) Y :=
    fun Y => mat_congr fun a _ m _ => by simp [ESN]
  have hl := loop_eq hc hT hT2 (fun n m => pack 320 700 (V n m)) Dn k (q + 1) le_rfl [] []
  rw [hE, hE, List.append_nil, List.append_nil] at hl
  refine ⟨_, _, ?_, hl⟩
  have hst' := step_ok is0 word hloc (by rw [Fintype.card_fin]; exact hq.trans (by decide))
    (by rw [Fintype.card_fin]; exact hw) he hst
  rw [Fintype.card_fin] at hst'
  have hD' : ∀ z ≤ q, ∀ m, nD is0 q Dn z m ≤ 2 ^ 160 := fun z hz m => nD_le is0 hq hD hz m
  have hV' : ∀ z ≤ q, ∀ m ≤ 7, ∀ s < 700, nV w e q V (nD is0 q Dn) z m s ≤ 2 ^ 160 :=
    fun z hz m hm s hs => nV_le hw he hV (hD' z hz m) hz hm hs
  -- cut the functions off outside the table, where nothing reads them
  refine ⟨⟨fun z m s => if z ≤ q ∧ m ≤ 7 ∧ s < 700 then nV w e q V (nD is0 q Dn) z m s else 0,
    fun z m => if z ≤ q then nD is0 q Dn z m else 0, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro p t y s hy hs hys
    have hz : (sameRecent p t).card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    dsimp only; rw [if_pos ⟨hz, min_le_right _ _, hs⟩]; exact hst'.slot p t y s hy hs hys
  · intro p t y hy
    have hz : (sameRecent p t).card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    rw [if_pos hz]; exact hst'.price p t y hy
  · intro z m s; dsimp only; split_ifs with h
    exacts [hV' z h.1 m h.2.1 s h.2.2, Nat.zero_le _]
  · intro z m; dsimp only; split_ifs with h
    exacts [hD' z h m, Nat.zero_le _]
  · refine mat_congr fun z hz m hm => ?_
    rw [pack_congr fun s hs => if_pos ⟨Nat.lt_succ_iff.mp hz, Nat.lt_succ_iff.mp hm, hs⟩, nX]
    split_ifs with h
    · exact packed_step hq hw he hV (hD' z (by omega) m) (by omega) h (by omega)
    · rw [pack_congr fun s _ => show nV w e q V (nD is0 q Dn) z m s = 0 by rw [nV, if_neg h]]
      simp [pack]
  · exact mat_congr fun z hz m _ => by rw [if_pos (by omega)]

theorem slot0 {v : ℕ → ℕ} (hv : ∀ s, v s < 2 ^ 320) : Nat.mod (pack 320 700 v) (Nat.pow 2 320) = v 0 := by
  have h : pack 320 700 v = v 0 + 2 ^ 320 * pack 320 699 fun i => v (i + 1) := pack_succ 699 v
  rw [h]
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (hv 0))

/-- **The program bounds the mean split cost.** -/
theorem run_sound {q : ℕ} (hq : q ≤ 20) {w0 wM : ℕ → ℕ → ℕ → ℕ → ℕ} (hw0 : WOK true rkWord0 q w0)
    (hwM : WOK false rkWordM q wM) {e : ℕ → ℕ} (he : EOK e) {c : Cst} (hc : COK e q c)
    {KM K0 K2M K20 : List (List (List ℕ))} (hKM : TOK q KM (PK wM)) (hK0 : TOK q K0 (PK w0))
    (hK2M : TOK q K2M (k2Entry false)) (hK20 : TOK q K20 (k2Entry true)) {bin : List ℕ}
    (hb : bin = (List.range (q + 1)).map fun n => q.choose n * 15 ^ (q - n)) {X D : List (List ℕ)}
    (hX : RunOK q (GS 0) X D) :
    meanCost (Fin q) ≤ (runF c q KM K0 K2M K20 bin X D : ℚ) / 2 ^ 160 := by
  have : Nonempty BgsRank0 := ⟨⟨0, by decide⟩⟩
  have : Nonempty BgsRankM := ⟨⟨0, by decide⟩⟩
  have hM := pairLocalM_of_hypR pairLocalCertHypR
  have h0 := pairLocal0_of_hypR pairLocalCertHypR
  have hit : ∀ n j X D k, RunOK q (GS j) X D → ∃ X' D', RunOK q (GS (j + n)) X' D' ∧ iter c q KM K2M k n X D = k X' D' := by
    intro n
    induction n with
    | zero => intro j X D k h; exact ⟨X, D, h, rfl⟩
    | succ n ih =>
      intro j X D k h
      obtain ⟨X1, D1, h1, e1⟩ := loop_ok hM hq hwM he hc hKM hK2M h (iter c q KM K2M k n)
      have hs : roundG false rkWordM (GS (I := Fin q) j) = GS (j + 1) := by
        funext p t y; exact (GS_succ j p t y).symm
      rw [hs] at h1
      obtain ⟨X2, D2, h2, e2⟩ := ih (j + 1) X1 D1 k h1
      exact ⟨X2, D2, by rwa [show j + (n + 1) = j + 1 + n by omega], e1.trans e2⟩
  obtain ⟨X1, D1, h1, e1⟩ := hit 10 0 X D (iter c q K0 K20 (fun X _ => fin q bin X) 1) hX
  obtain ⟨X2, D2, h2, e2⟩ := loop_ok h0 hq hw0 he hc hK0 hK20 h1 fun X _ => fin q bin X
  have er : runF c q KM K0 K2M K20 bin X D = fin q bin X2 := e1.trans e2
  obtain ⟨V, Dn, hst, hV, -, hX2, -⟩ := h2
  have hfin : fin q bin X2 = cd (ESN q (fun n => V n (min n 7) 0) 0) (4 * q) := by
    unfold fin
    rw [hX2, pick_mat, mp_eq, List.map_map, hb, dot_map, zero_add, sum_range_map]
    unfold ESN
    refine congrArg (fun x => cd x (4 * q)) (Finset.sum_congr rfl fun n _ => ?_)
    refine congrArg (q.choose n * 15 ^ (q - n) * ·) ?_
    rw [zero_add, Function.comp_apply]
    have h160 : 2 ^ 160 < 2 ^ 320 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    exact slot0 (v := V n (min n 7)) fun s => lt_of_le_of_lt (hV n (min n 7) s) h160
  rw [er, hfin, le_div_iff₀ (by positivity)]
  refine (meanCost_le (V := fun n => V n (min n 7) 0) fun p t hpt => ?_).trans ?_
  · have hso : (sameOwner p t).card = (sameRecent p t).card := by
      congr 1; ext i; simp [sameOwner, sameRecent, hpt i]
    have := hst.slot p t 1 0 zero_le_one (by decide) (by norm_num)
    rwa [hso] at this
  · rw [Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (le_cd _ _)
    rw [pow_mul]; norm_num

end ShrincsGolfCandidate.M167_2832.SplitFast
