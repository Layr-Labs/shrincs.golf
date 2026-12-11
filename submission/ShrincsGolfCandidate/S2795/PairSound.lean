import ShrincsGolfCandidate.S2795.PairTable

/-!
# Soundness of the single-path table for the middle rounds (`Sound.lean`)

`Kchk`, `Tchk` and `Mchk` are closed checks on the literals. The local law (`LawOK`) and the last round's values stay
hypotheses: a later certificate has to supply them.
-/

namespace P512S

open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_div pack_succ pack_append)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr umean_mono umean_sum)
open P512

/-- Slot `i` of `a`. -/
def slot (W a i : ℕ) : ℕ := a / (2 ^ W) ^ i % 2 ^ W

theorem pack_slot {W : ℕ} : ∀ (n a : ℕ), a < (2 ^ W) ^ n → pack W n (slot W a) = a
  | 0, a, h => by simp at h; subst h; rfl
  | n + 1, a, h => by
    have h2 : 0 < 2 ^ W := by positivity
    have e : (fun i => slot W a (i + 1)) = slot W (a / 2 ^ W) := by
      funext i; unfold slot; rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [pack_succ, e, pack_slot n (a / 2 ^ W) (by rw [Nat.div_lt_iff_lt_mul h2, ← pow_succ]; exact h)]
    unfold slot; rw [pow_zero, Nat.div_one]; exact Nat.mod_add_div a _

theorem slot_pack {W n i : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ W) (hi : i < n) : slot W (pack W n f) i = f i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  unfold slot
  rw [pack_div (d + 1) fun j hj => h j (by omega), pack_succ, Nat.add_mul_mod_self_left, Nat.add_zero, Nat.mod_eq_of_lt (h i hi)]

/-- Entry `[a][b][c]`. -/
noncomputable def at3 (V : List (List (List ℕ))) (a b c : ℕ) : ℕ := nth 0 (nth [] (nth [] V a) b) c

/-- Slots of the local table. -/
noncomputable def kd (W : ℕ) (K : List (List (List ℕ))) (s c x e : ℕ) : ℕ := slot W (at3 K s c x) e

/-! ### Closed checks -/

/-- Sum of the lowest `n` slots. -/
def dsum (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a % B + dsum B n (a / B)
/-- All entries are below `Y`; sum of their lowest `n` slots. -/
def rowS (B n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => dsum B n a + rowS B n l
/-- Row 8 from entry `x` on. -/
def row8 (B s : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | x, a :: l => Nat.ble (bw s x * 2 ^ 24) (a % B) && row8 B s (x + 1) l
/-- Rows `c, c + 1, ...` at group load `s`. -/
def rowsC (B Y n s : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | c, r :: l => Nat.beq r.length (s + 1) && r.all (fun a => Nat.blt a Y) &&
      Nat.ble (rowS B n r) (2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)) && (Nat.blt c 8 || row8 B s 0 r) && rowsC B Y n s (c + 1) l
def tabC (B Y n : ℕ) : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | s, R :: l => Nat.beq R.length (min s 8 + 1) && rowsC B Y n s 0 R && tabC B Y n (s + 1) l
/-- Shape, slot range, total mass and row 8 of the local table. -/
def Kchk (q W D : ℕ) (K : List (List (List ℕ))) : Bool :=
  Nat.beq K.length (q + 1) && tabC (2 ^ W) ((2 ^ W) ^ (D + 1)) (D + 1) 0 K
/-- Last-round literals: `n` slots with total at most `2 ^ E`. -/
def Tchk (W n E : ℕ) (T : List ℕ) : Bool := T.all fun a => Nat.blt a ((2 ^ W) ^ n) && Nat.ble (dsum (2 ^ W) n a) (2 ^ E)
/-- No slot overflows in `N` rounds. -/
def Mchk (W n E q N : ℕ) : Bool :=
  Nat.ble (3 * q + 24) W && Nat.blt ((2 ^ 14 + 1) * 2 ^ (3 * q + 10) * mN n E N + 2 ^ (3 * q + 24)) (2 ^ W)

theorem dsum_eq {W : ℕ} : ∀ (n a : ℕ), dsum (2 ^ W) n a = ∑ i ∈ Finset.range n, slot W a i
  | 0, _ => rfl
  | n + 1, a => by
    rw [Finset.sum_range_succ', dsum, dsum_eq n, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by unfold slot; rw [pow_succ', Nat.div_div_eq_div_mul]
    · simp [slot]

theorem rowS_eq {W n : ℕ} : ∀ r : List ℕ, rowS (2 ^ W) n r = ∑ x ∈ Finset.range r.length, ∑ i ∈ Finset.range n, slot W (nth 0 r x) i
  | [] => rfl
  | a :: r => by
    rw [List.length_cons, Finset.sum_range_succ', rowS, rowS_eq r, dsum_eq, add_comm]; rfl

theorem row8_ok {B s : ℕ} : ∀ (r : List ℕ) (x0 : ℕ), row8 B s x0 r = true → ∀ x < r.length, bw s (x0 + x) * 2 ^ 24 ≤ nth 0 r x % B
  | [], _, _, _, h => absurd h (by simp)
  | a :: r, x0, h, x, hx => by
    rw [row8, Bool.and_eq_true, Nat.ble_eq] at h
    cases x with
    | zero => exact h.1
    | succ x =>
      have := row8_ok r (x0 + 1) h.2 x (by simpa using hx)
      rwa [show x0 + 1 + x = x0 + (x + 1) by omega] at this

/-- What `rowsC` says about one row. -/
structure RowOK (W Y n s c : ℕ) (r : List ℕ) : Prop where
  len : r.length = s + 1
  lt : ∀ a ∈ r, a < Y
  mass : ∑ x ∈ Finset.range (s + 1), ∑ i ∈ Finset.range n, slot W (nth 0 r x) i ≤ 2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)
  r8 : 8 ≤ c → ∀ x ≤ s, bw s x * 2 ^ 24 ≤ nth 0 r x % 2 ^ W

theorem rowsC_ok {W Y n s : ℕ} : ∀ (R : List (List ℕ)) (c0 : ℕ), rowsC (2 ^ W) Y n s c0 R = true →
    ∀ c < R.length, RowOK W Y n s (c0 + c) (nth [] R c)
  | [], _, _, _, h => absurd h (by simp)
  | r :: R, c0, h, c, hc => by
    simp only [rowsC, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    cases c with
    | zero =>
      refine ⟨h1, fun a ha => Nat.le_of_ble_eq_true (h2 a ha), by rw [← h1]; exact (rowS_eq (W := W) (n := n) r).symm.trans_le h3, fun h8 x hx => ?_⟩
      have h4' : row8 (2 ^ W) s 0 r = true := by
        rcases Bool.or_eq_true _ _ ▸ h4 with h | h
        · have : c0 + 1 ≤ 8 := Nat.le_of_ble_eq_true h
          omega
        · exact h
      have := row8_ok r 0 h4' x (by omega)
      rwa [Nat.zero_add] at this
    | succ c =>
      have := rowsC_ok R (c0 + 1) h5 c (by simpa using hc)
      rwa [show c0 + 1 + c = c0 + (c + 1) by omega] at this

theorem tabC_ok {W Y n : ℕ} : ∀ (K : List (List (List ℕ))) (s0 : ℕ), tabC (2 ^ W) Y n s0 K = true → ∀ s < K.length,
    (nth [] K s).length = min (s0 + s) 8 + 1 ∧ ∀ c ≤ min (s0 + s) 8, RowOK W Y n (s0 + s) c (nth [] (nth [] K s) c)
  | [], _, _, _, h => absurd h (by simp)
  | R :: K, s0, h, s, hs => by
    simp only [tabC, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases s with
    | zero =>
      refine ⟨h1, fun c hc => ?_⟩
      have := rowsC_ok R 0 h2 c (by rw [Nat.add_zero] at hc; omega)
      rwa [Nat.zero_add] at this
    | succ s =>
      have := tabC_ok K (s0 + 1) h3 s (by simpa using hs)
      rwa [show s0 + 1 + s = s0 + (s + 1) by omega] at this

theorem nth_mem {α : Type} (d : α) {l : List α} {i : ℕ} (h : i < l.length) : nth d l i ∈ l := by
  rw [nth_eq]; simp [List.getD, h]

theorem list_rl {α : Type} (d : α) (l : List α) : l = rl l.length fun i => nth d l i := by
  refine List.ext_getElem (by simp [rl]) fun i h1 h2 => ?_
  simp [rl, nth_eq, List.getD, h1]

theorem kchk_ok {q W D : ℕ} {K : List (List (List ℕ))} (h : Kchk q W D K = true) :
    Shape q K (fun s c x => pack W (D + 1) (kd W K s c x)) ∧ MassK q D (kd W K) ∧ Row8 q (kd W K) ∧
      ∀ s c x e, s ≤ q → c ≤ s → c ≤ 8 → x ≤ s → D < e → kd W K s c x e = 0 := by
  simp only [Kchk, Bool.and_eq_true, Nat.beq_eq] at h
  have hr : ∀ s ≤ q, (nth [] K s).length = min s 8 + 1 ∧
      ∀ c ≤ min s 8, RowOK W ((2 ^ W) ^ (D + 1)) (D + 1) s c (nth [] (nth [] K s) c) := fun s hs => by
    have := tabC_ok K 0 h.2 s (by omega)
    rwa [Nat.zero_add] at this
  have hlt : ∀ s c x, s ≤ q → c ≤ min s 8 → x ≤ s → at3 K s c x < (2 ^ W) ^ (D + 1) := fun s c x hs hc hx => by
    have r := (hr s hs).2 c hc
    refine r.lt _ ?_
    exact nth_mem 0 (by rw [r.len]; omega)
  refine ⟨fun s hs => ?_, fun s c hs hc h8 => ((hr s hs).2 c (by omega)).mass, fun s x hs h8 hx => ?_, fun s c x e hs hc h8 hx he => ?_⟩
  · rw [list_rl [] (nth [] K s), (hr s hs).1]
    refine rl_congr rfl fun c hc => ?_
    have r := (hr s hs).2 c (by omega)
    rw [list_rl 0 (nth [] (nth [] K s) c), r.len]
    refine rl_congr rfl fun x hx => ?_
    exact (pack_slot _ _ (hlt s c x hs (by omega) (by omega))).symm
  · have := ((hr s hs).2 8 (by omega)).r8 le_rfl x hx
    simpa [kd, slot, at3] using this
  · have := (hlt s c x hs (by omega) hx).trans_le (Nat.pow_le_pow_right (by positivity) (show D + 1 ≤ e from he))
    unfold kd slot; rw [Nat.div_eq_of_lt this, Nat.zero_mod]

theorem tchk_ok {W n E : ℕ} {T : List ℕ} (h : Tchk W n E T = true) (c : ℕ) :
    nth 0 T c = pack W n (slot W (nth 0 T c)) ∧ ∑ i ∈ Finset.range n, slot W (nth 0 T c) i ≤ 2 ^ E := by
  simp only [Tchk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  by_cases hc : c < T.length
  · have := h (nth 0 T c) (nth_mem 0 hc)
    exact ⟨(pack_slot n _ (Nat.le_of_ble_eq_true this.1)).symm, by rw [← dsum_eq]; exact this.2⟩
  · have h0 : nth 0 T c = 0 := by rw [nth_eq]; simp [List.getD, show T.length ≤ c by omega]
    rw [h0]
    have : ∀ i, slot W 0 i = 0 := fun i => by simp [slot]
    simp [pack, this]

/-! ### Soundness -/

/-- Table entry of the target's state: owner load (at most 8), rest of the group, rest of the low-bit class. -/
noncomputable def atS {I : Type} [Fintype I] (V : List (List (List ℕ))) (own : I → Owner) (t : Owner) : ℕ :=
  at3 V (min (clA own t).card 8) ((clG own t).card - min (clA own t).card 8) ((clL own t).card - (clG own t).card)

/-- **Soundness of the kernel program.** After `n` middle rounds, slot `i` of the entry of any start state bounds
    `2 ^ E` times the moment `p + 1` of the path's coverage over the signatures with total score `i` (slot `J`, only for
    `p = 1`: score at least `J`). -/
theorem run_sound {p W J D E q n : ℕ} (hp : p ≤ 1) {T : List ℕ} {K : List (List (List ℕ))} (hK : Kchk q W D K = true)
    (hT : Tchk W (J + p) E T = true) (hM : Mchk W (J + p) E q n = true) {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ}
    (hL : ∀ a, 0 ≤ L a) (law : LawOK sc (p + 1) q (kd W K))
    (last : ∀ a ≤ q, min (ls a) J < J + p → L a * 2 ^ E ≤ slot W (nth 0 T (min a 8)) (min (ls a) J)) :
    ∃ V, run p W J q n T K = sum3 V ∧ (∀ k, runK k p W J q n T K = k V) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ (own : I → Owner) (t : Owner) (l : Pth n),
        ∀ i < J + p, mom sc ls L (p + 1) n own t l (fun z => min z J = i) * 2 ^ E ≤ slot W (atS V own t) i := by
  obtain ⟨k1, k2, k3, k4⟩ := kchk_ok hK
  simp only [Mchk, Bool.and_eq_true, Nat.ble_eq] at hM
  have hM2 : (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * mN (J + p) E n + 2 ^ (3 * q + 24) < 2 ^ W := Nat.le_of_ble_eq_true hM.2
  have hT' : ∀ c ≤ 8, ∑ i ∈ Finset.range (J + p), slot W (nth 0 T c) i ≤ 2 ^ E := fun c _ => (tchk_ok hT c).2
  have hi : Rep q (init q T) fun c b h => pack W (J + p) (itU J (J + p) D q (kd W K) (fun c => slot W (nth 0 T c)) 0 c b h) := by
    intro c hc hcq
    rw [init_rep q T c hc hcq]
    exact rl_congr rfl fun b _ => rl_congr rfl fun h _ => (tchk_ok hT c).1
  obtain ⟨V, hV, hk⟩ := iterK_eq hp hM.1 k1 k2 hT' hM2 n 0 (by omega) _ hi
  refine ⟨V, by rw [run_eq, runK_eq, hk], fun k => by rw [runK_eq, hk], ?_⟩
  intro I _ _ hI own t l i hin
  have b := rounds_ok (I := I) (m := p + 1) hI (show J + p = J ∨ J + p = J + 1 by omega) hL law k3 k4
    (T := fun c => slot W (nth 0 T c)) last n own t l i hin
  refine b.trans (le_of_eq ?_)
  have h1 := Finset.card_le_card (clA_sub own t)
  have h2 := Finset.card_le_card (clG_sub own t)
  have h3 : (clL own t).card ≤ q := hI ▸ Finset.card_le_univ _
  unfold atS at3
  rw [hV _ (min_le_right _ 8) (by omega), nth_map [] _ (by omega), nth_map 0 _ (by omega), Nat.zero_add]
  rw [slot_pack (fun j hj => ?_) hin]
  have hm := mass_itU (J := J) k2 hT' n (min (clA own t).card 8) ((clG own t).card - min (clA own t).card 8)
    ((clL own t).card - (clG own t).card) (min_le_right _ 8) (by omega)
  refine lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)).trans hm) ?_
  refine lt_of_le_of_lt ?_ hM2
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)

section
attribute [local instance 10] Classical.propDecidable

/-- A class of scores that only depends on `min z J` is a sum of slots. -/
theorem mom_split {I : Type} [Fintype I] [DecidableEq I] {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ} {m n J N : ℕ}
    (hL : ∀ a, 0 ≤ L a) (own : I → Owner) (t : Owner) (l : Pth n) {P : ℕ → Prop} (hP : ∀ z, P z → P (min z J) ∧ min z J < N) :
    mom sc ls L m n own t l P ≤ ∑ i ∈ Finset.range N, if P i then mom sc ls L m n own t l (fun z => min z J = i) else 0 := by
  have h1 : ∀ i, (if P i then mom sc ls L m n own t l (fun z => min z J = i) else 0) = umean (I → Tape n) fun h =>
      if P i ∧ min (scr sc ls n own t l h) J = i then pre n own t l h ^ m * L (load n own t l h) else 0 := fun i => by
    by_cases hc : P i
    · simp only [hc, if_true, true_and]; exact umean_congr fun h => by congr
    · simp only [hc, if_false, false_and]; simp [umean]
  simp_rw [h1]
  rw [← umean_sum]
  refine umean_mono fun h => ?_
  have hX : 0 ≤ pre n own t l h ^ m * L (load n own t l h) := mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
  split_ifs with hc
  · obtain ⟨a, b⟩ := hP _ hc
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => if P i ∧ min (scr sc ls n own t l h) J = i then
      pre n own t l h ^ m * L (load n own t l h) else 0) (fun i _ => by split_ifs; exacts [hX, le_rfl]) (Finset.mem_range.mpr b))
    exact (if_pos ⟨a, rfl⟩).symm
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hX, le_rfl]

/-- **Both moments.** Table `VA` bounds the first moment of the heavy part, table `VB` the second moment of the light part,
    for every path, every start state and every score `z0` of the earlier rounds. A path is heavy if its scores add up to
    less than `J`. -/
theorem two_moments {WA WB J D EA EB q n : ℕ} {TA TB : List ℕ} {KA KB : List (List (List ℕ))}
    (kA : Kchk q WA D KA = true) (kB : Kchk q WB D KB = true) (tA : Tchk WA J EA TA = true)
    (tB : Tchk WB (J + 1) EB TB = true) (mA : Mchk WA J EA q n = true) (mB : Mchk WB (J + 1) EB q n = true)
    {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L1 L2 : ℕ → ℚ} (h1 : ∀ a, 0 ≤ L1 a) (h2 : ∀ a, 0 ≤ L2 a)
    (lawA : LawOK sc 1 q (kd WA KA)) (lawB : LawOK sc 2 q (kd WB KB))
    (lastA : ∀ a ≤ q, ls a < J → L1 a * 2 ^ EA ≤ slot WA (nth 0 TA (min a 8)) (ls a))
    (lastB : ∀ a ≤ q, L2 a * 2 ^ EB ≤ slot WB (nth 0 TB (min a 8)) (min (ls a) J)) :
    ∃ VA VB, (∀ k, runK k 0 WA J q n TA KA = k VA) ∧ (∀ k, runK k 1 WB J q n TB KB = k VB) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ (own : I → Owner) (t : Owner) (l : Pth n) (z0 : ℕ),
        mom sc ls L1 1 n own t l (fun z => z0 + z < J) * 2 ^ EA ≤
          (∑ i ∈ Finset.range J, if z0 + i < J then slot WA (atS VA own t) i else 0 : ℕ) ∧
        mom sc ls L2 2 n own t l (fun z => J ≤ z0 + z) * 2 ^ EB ≤
          (∑ i ∈ Finset.range (J + 1), if J ≤ z0 + i then slot WB (atS VB own t) i else 0 : ℕ) := by
  obtain ⟨VA, -, a1, a2⟩ := run_sound (p := 0) (ls := ls) (by omega) kA tA mA h1 lawA fun a ha hl => by
    have hl' : ls a < J := by omega
    rw [min_eq_left hl'.le]; exact lastA a ha hl'
  obtain ⟨VB, -, b1, b2⟩ := run_sound (p := 1) (ls := ls) le_rfl kB tB mB h2 lawB fun a ha _ => lastB a ha
  refine ⟨VA, VB, a1, b1, fun {I} _ _ hI own t l z0 => ⟨?_, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (mom_split (J := J) (N := J) h1 own t l fun z hz => ⟨by omega, by omega⟩)
      (by positivity)).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs
    · exact a2 hI own t l i (Finset.mem_range.mp hi)
    · rw [zero_mul]
  · refine (mul_le_mul_of_nonneg_right (mom_split (J := J) (N := J + 1) h2 own t l fun z hz => ⟨by omega, by omega⟩)
      (by positivity)).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs
    · exact b2 hI own t l i (Finset.mem_range.mp hi)
    · rw [zero_mul]

end
end P512S
