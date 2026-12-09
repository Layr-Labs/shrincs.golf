import ShrincsGolfCandidate.Match.CodeWFireR0

/-! # Firewall: the target's own owners (`CodeWFireD.lean`, copy of `S2795/FireD.lean`)

After the siblings, direct coverage also asks that in every round the target's owner or the next one is opened. If both are unopened,
7 siblings in each of the two rounds are opened: shift these 14 signatures and add one that agrees with the target in both rounds. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

def RelD (M r o : Nat) : Prop := o < 8 ∧ (r = 1 → o < 4) ∧ r ≠ M + 1

theorem kpD {M x e : Nat} (ht : Zt t) (hM : 2 ≤ M) (hM' : M ≤ 13) (hx : 0 < x ∧ x < 8) (he : e < 512) {c : Choice}
    (h1 : owner (2 ^ j) c (M + 1) = x) (h2 : owner (2 ^ j) c M ≠ 0) : Kp (2 ^ j) t (fun r _ => r = M) (RelD M) c (act (mk (M + 1) e) c) := by
  obtain ⟨a0, a1, a2, a3⟩ := mk_gen (U := 2 ^ j) (R := M + 1) (e := e) he (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := mk_late (U := 2 ^ j) (R := M + 1) (e := e) (by omega) a3
  have s0 := dig3 (2 ^ j) c (r := M) (by omega) (by omega)
  have s1 : M + 1 < 14 → owner (2 ^ j) c (M + 2) / 8 = owner (2 ^ j) c (M + 1) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := M + 1) (by omega) h
  have s2 : M + 2 < 14 → owner (2 ^ j) c (M + 3) / 8 = owner (2 ^ j) c (M + 2) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := M + 2) (by omega) h
  have ow : ∀ r ≤ 14, r + 2 ≤ M ∨ M + 4 ≤ r → owner (2 ^ j) (act (mk (M + 1) e) c) r = owner (2 ^ j) c r := fun r hr h => by
    refine owner_same (by omega) ?_
    rcases h with h | h
    · exact a0 r (by omega)
    · have := b3 (r - (M + 4)) (by omega)
      rwa [show M + 1 + 3 + (r - (M + 4)) = r by omega] at this
  have lf : ∀ r ≤ 14, r + 3 ≤ M ∨ M + 1 ≤ r → (act (mk (M + 1) e) c).leaf r = c.leaf r := fun r hr h => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  -- the owner one round earlier
  have prev : owner (2 ^ j) c (M - 1) < 16 → (M = 2 ∧ owner (2 ^ j) c 1 % 4 = 0 ∧ owner (2 ^ j) c 1 ≠ 0) ∨ (3 ≤ M ∧ owner (2 ^ j) c (M - 1) = 8) := fun h => by
    rcases Nat.eq_or_lt_of_le hM with rfl | h3
    · have := dig4 (2 ^ j) c (r := 1) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this h s0 h1
      exact .inl ⟨rfl, by omega, by omega⟩
    · have := dig3 (2 ^ j) c (r := M - 1) (by omega) (by omega)
      rw [show M - 1 + 1 = M by omega] at this
      exact .inr ⟨h3, by omega⟩
  -- no relevant owner in the rounds that move
  have mid : ∀ r, 1 ≤ r → r ≤ 14 → M < r + 2 → r < M + 4 → RelD M r (owner (2 ^ j) c r) → False := fun r hr hr' h3 h4 hR => by
    obtain ⟨r1, r2, r3⟩ := hR
    have : r = M - 1 ∨ r = M ∨ r = M + 2 ∨ r = M + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rcases prev (by omega) with ⟨rfl, h5, h6⟩ | ⟨h5, h6⟩
      · have := r2 rfl; simp only [Nat.reduceSub] at this; omega
      · omega
    · omega
    · have := s1 (by omega); omega
    · have := s1 (by omega); have := s2 (by omega); omega
  have zero : ∀ r, 1 ≤ r → r ≤ 14 → M < r + 2 → r < M + 4 → owner (2 ^ j) c r ≠ 0 := fun r hr hr' h3 h4 h => by
    by_cases h5 : r = M + 1
    · subst h5; omega
    · exact mid r hr hr' h3 h4 ⟨by omega, fun _ => by omega, h5⟩
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd hl h0 hme => ?_, fun h0 => ?_, lf 14 le_rfl (by omega), rfl⟩
  · by_cases h : r + 2 ≤ M ∨ M + 4 ≤ r
    · rw [ow r hr' h, ho]
    · subst ho; exact (mid r hr hr' (by omega) (by omega) hR).elim
  · by_cases h : r + 2 ≤ M ∨ M + 4 ≤ r
    swap
    · exact (zero r (by omega) (by omega) (by omega) (by omega) h0).elim
    refine ⟨by rw [ow r (by omega) h, h0], ?_⟩
    by_cases h' : r + 3 ≤ M ∨ M + 1 ≤ r
    · exact (meets_congr (lf r (by omega) h') rfl d).mpr hme
    obtain rfl : M = r + 2 := by omega
    -- round `M - 2`: the leaf stays in its block
    have hlt := leaf_lt c r
    have h16 := L16 r
    have hnext : owner (2 ^ j) c (r + 1) = c.leaf r := by rw [owner_succ _ _ (by omega), h0, child0 _ _ hlt]
    have e1 := fun e => mk_leaf (r + 2 + 1) e r (by omega)
    simp only [show ¬ r + 1 = r + 2 + 1 by omega, show ¬ r + 2 = r + 2 + 1 by omega, if_false, if_true, roundL_mid (r := r + 2) (by omega) (by omega)] at e1
    rcases prev (by rw [show r + 2 - 1 = r + 1 by omega, hnext]; omega) with ⟨h5, h6, h7⟩ | ⟨h5, h6⟩
    · obtain rfl : r = 0 := by omega
      simp only [Nat.zero_add] at hnext e1 h6 h7 ⊢
      rw [hnext] at h6 h7
      rw [roundL_lo (r := 0) (by omega), roundL_lo (r := 1) (by omega)] at e1
      rw [roundL_lo (by omega)] at hd hlt
      have e2 : (act (mk 3 e) c).leaf 0 = e / 128 ^^^ c.leaf 0 := by
        rw [leaf_act, e1, show 2 ^ (4 + 3) = 128 from rfl, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      have k := agr_shift (c.leaf 0) hlt h6 h7 (e / 128) (by omega)
      unfold meets at hme ⊢
      rw [roundL_lo (by omega), ht.leaf, digit_act] at *
      rw [e2, k d (by omega), k (d + 1) (by omega)]
      exact hme
    · rw [show r + 2 - 1 = r + 1 by omega, hnext] at h6
      obtain rfl : r = 1 := by
        by_contra h8
        rw [roundL_mid (by omega) (by omega)] at hlt; omega
      simp only [Nat.reduceAdd] at e1 ⊢
      rw [roundL_lo (r := 1) (by omega), roundL_mid (r := 2) (by omega) (by omega)] at e1
      have e2 : (act (mk 4 e) c).leaf 1 = e / 64 ^^^ 8 := by
        rw [leaf_act, e1, h6, show 2 ^ (3 + 3) = 64 from rfl, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      have x8 : ∀ y : Fin 8, 8 ≤ y.val ^^^ 8 := by decide +kernel
      exact (meets_top _ (ht.leaf 1) d (by rw [e2]; exact x8 ⟨e / 64, by omega⟩)).mpr ((meets_top _ (ht.leaf 1) d (by omega)).mp hme)
  · by_cases h : 14 + 2 ≤ M ∨ M + 4 ≤ 14
    · rw [ow 14 le_rfl h, h0]
    · exact (zero 14 (by omega) le_rfl (by omega) (by omega) h0).elim

/-- All siblings processed, and the clause on own owners for rounds 2 to `k - 1`. -/
def SD (U : Nat) (t : Choice) (k : Nat) (H : ι → Choice) : Prop := St U t 208 2 1 H ∧
  ∀ r, 2 ≤ r → r < k → opened U (Set.range H) r 0 ∨ opened U (Set.range H) (r + 1) 0

/-- The digits of round `r` agree. Several ranks of a middle round stand for one word. -/
def sameW (t f : Choice) (r : Nat) : Prop := f.digits r = t.digits r

theorem meets_sameW {r d : Nat} {f : Choice} (ht : Zt t) (hl : f.leaf r = 0) (hw : sameW t f r) : meets r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  unfold Choice.digit; rw [hw]

/-- Agreement with the target in rounds `m` and `m + 1`: same word, not same rank. -/
def same2 (j m : Nat) (t f : Choice) : Prop := owner (2 ^ j) f m = 0 ∧ f.leaf m = 0 ∧ f.leaf (m + 1) = 0 ∧ sameW t f m ∧ sameW t f (m + 1)

/-- First rank with the word of rank `k`. -/
def fst (k : Nat) : Nat := (words 2).idxOf ((words 2).getD k [])
/-- Every middle word has at least 4 ranks, from `fst` on. -/
theorem four : ∀ k < 255, ∀ i < 4, fst k + i < 255 ∧ (words 2).getD (fst k + i) [] = (words 2).getD k [] := by decide +kernel
theorem words_mid {r : Nat} (h : 2 ≤ r) (h' : r < 14) : words r = words 2 := by
  have : caps r = caps 2 ∧ roundE r = roundE 2 := by
    unfold caps roundE
    simp only [if_neg (show ¬ r = 0 by omega), if_neg (show ¬ r = 1 by omega), if_neg (show ¬ r < 2 by omega), if_pos h']; exact ⟨rfl, rfl⟩
  unfold words
  rw [if_pos ⟨h, h'⟩, if_pos ⟨le_rfl, by decide⟩, this.1, this.2]

theorem owner_congr {U : Nat} {c c' : Choice} (hu : c.u = c'.u) : ∀ m ≤ 15, (∀ r < m, c.leaf r = c'.leaf r) → owner U c m = owner U c' m
  | 0, _, _ => by rw [owner_zero, owner_zero, hu]
  | m + 1, hm, h => by rw [owner_succ _ _ hm, owner_succ _ _ hm, owner_congr hu m (by omega) fun r hr => h r (by omega), h m (by omega)]

theorem roundN_mid {r : Nat} (h : 2 ≤ r) (h' : r < 14) : roundN r = 255 := by
  unfold roundN; rw [if_neg (by omega), if_neg (by omega), if_pos h']

theorem card_same2 (hj : 1 ≤ j) (m : Nat) (t : Choice) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    Fintype.card Choice ≤ 512 * (8 * 8 * (64 * 64)) * gc (same2 j m t) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have hmk : ∀ e < 512, owner (2 ^ j) (mk m e) m = e := fun e he => by
    rcases Nat.eq_or_lt_of_le hm with rfl | h3
    · exact (mk_two he hU).2.2
    · exact (mk_gen he h3 (by omega)).2.2.2
  have N : ∀ r : Fin 15, r.val = m ∨ r.val = m + 1 → roundN r.val = 255 := fun r h => roundN_mid (by omega) (by omega)
  let c (f : Choice) : Choice := act (mk m (owner (2 ^ j) f m)) f
  let g (f : Choice) : Choice := ⟨(c f).u, fun r => if r.val = m ∨ r.val = m + 1 then 0 else (c f).lf r, fun r => if h : r.val = m ∨ r.val = m + 1 then ⟨fst (t.wd r).val + (f.wd r).val % 4, (four _ (lt_of_lt_of_eq (t.wd r).2 (N r h)) _ (Nat.mod_lt _ (by decide))).1.trans_eq (N r h).symm⟩ else f.wd r⟩
  have gw : ∀ f (r : Fin 15) (_ : r.val = m ∨ r.val = m + 1), ((g f).wd r).val = fst (t.wd r).val + (f.wd r).val % 4 := fun f r h => by simp only [g, dif_pos h]
  have gs : ∀ f r, r = m ∨ r = m + 1 → sameW t (g f) r := fun f r h => by
    have hr : r < 15 := by omega
    unfold sameW Choice.digits digitsOf
    rw [dif_pos hr, dif_pos hr, gw f ⟨r, hr⟩ h, words_mid (r := r) (by omega) (by omega)]
    exact (four _ (lt_of_lt_of_eq (t.wd ⟨r, hr⟩).2 (N ⟨r, hr⟩ h)) _ (Nat.mod_lt _ (by decide))).2
  have gl : ∀ f r, (g f).leaf r = if r = m ∨ r = m + 1 then 0 else (c f).leaf r := fun f r => by
    unfold Choice.leaf
    split_ifs with h h1 h1
    · simp only [g, if_pos h1]; rfl
    · simp only [g, if_neg h1]
    · rfl
    · rfl
  let m0 : Fin 15 := ⟨m, by omega⟩
  let m1 : Fin 15 := ⟨m + 1, by omega⟩
  have q4 : ∀ (f : Choice) (r : Fin 15), r.val = m ∨ r.val = m + 1 → (f.wd r).val / 4 < 64 := fun f r h => by have := lt_of_lt_of_eq (f.wd r).2 (N r h); omega
  refine card_fresh (D := Fin 512 × (Fin 8 × Fin 8) × (Fin 64 × Fin 64)) _ (by simp [Fintype.card_prod, Fintype.card_fin]) (same2 j m t) g
    (fun f => (⟨owner (2 ^ j) f m, owner_lt _ f (by omega)⟩, (⟨f.leaf m, (dig3 (2 ^ j) f hm (by omega)).2.2⟩, ⟨f.leaf (m + 1), (dig3 (2 ^ j) f (r := m + 1) (by omega) (by omega)).2.2⟩),
      (⟨(f.wd m0).val / 4, q4 f m0 (.inl rfl)⟩, ⟨(f.wd m1).val / 4, q4 f m1 (.inr rfl)⟩)))
    (fun f => ⟨?_, ?_, ?_, gs f m (.inl rfl), gs f (m + 1) (.inr rfl)⟩) (fun f f' h h' => ?_)
  · rw [owner_congr (c := g f) (c' := c f) rfl m (by omega) fun r hr => (gl f r).trans (if_neg (by omega))]
    simp only [c]
    rw [owner_act _ _ m (by omega), hmk _ (owner_lt _ f (by omega)), Nat.xor_self]
  · rw [gl, if_pos (.inl rfl)]
  · rw [gl, if_pos (.inr rfl)]
  · have k1 : owner (2 ^ j) f m = owner (2 ^ j) f' m := congrArg (fun x => x.1.val) h
    have k2 : f.leaf m = f'.leaf m := congrArg (fun x => x.2.1.1.val) h
    have k3 : f.leaf (m + 1) = f'.leaf (m + 1) := congrArg (fun x => x.2.1.2.val) h
    have k4 : (f.wd m0).val / 4 = (f'.wd m0).val / 4 := congrArg (fun x => x.2.2.1.val) h
    have k5 : (f.wd m1).val / 4 = (f'.wd m1).val / 4 := congrArg (fun x => x.2.2.2.val) h
    have lv : ∀ (f : Choice) (r : Fin 15), f.leaf r.val = (f.lf r).val := fun f r => by unfold Choice.leaf; rw [dif_pos r.2]
    have key : c f = c f' := by
      have e1 : (c f).u = (c f').u := congrArg (fun x => x.u) (h' : (⟨_, _, _⟩ : Choice) = ⟨_, _, _⟩)
      have e2 : (c f).lf = (c f').lf := funext fun r => by
        by_cases hr : r.val = m ∨ r.val = m + 1
        · have : f.lf r = f'.lf r := Fin.ext (by rw [← lv, ← lv]; rcases hr with hr | hr <;> rw [hr] <;> assumption)
          show fx _ (f.lf r) = fx _ (f'.lf r)
          rw [this, k1]
        · have := congrFun (congrArg Choice.lf h') r
          simp only [g, if_neg hr] at this; exact this
      have e3 : (c f).wd = (c f').wd := funext fun r => by
        show f.wd r = f'.wd r
        by_cases hr : r.val = m ∨ r.val = m + 1
        · have e := congrArg (fun x : Choice => (x.wd r).val) h'
          simp only [gw f r hr, gw f' r hr] at e
          have k : (f.wd r).val / 4 = (f'.wd r).val / 4 := by
            rcases hr with hr | hr
            · obtain rfl : r = m0 := Fin.ext hr
              exact k4
            · obtain rfl : r = m1 := Fin.ext hr
              exact k5
          exact Fin.ext (by omega)
        · have := congrFun (congrArg Choice.wd h') r
          simp only [g, dif_neg hr] at this; exact this
      generalize c f = x at e1 e2 e3 ⊢
      generalize c f' = y at e1 e2 e3 ⊢
      cases x; cases y; simp only at e1 e2 e3; subst e1 e2 e3; rfl
    simp only [c, k1] at key
    exact act_inj _ key

theorem blk_ex {L x : Nat} (hx : x < 2 ^ L) (h0 : x ≠ 0) : ∃ d < L, blk L d x := by
  by_contra h
  push Not at h
  have : ∀ d ≤ L, agr L d 0 x := fun d => by
    induction d with
    | zero => intro _; show 0 / _ = x / _; rw [Nat.zero_div, Nat.sub_zero, Nat.div_eq_of_lt hx]
    | succ d ih => intro hd; by_contra h1; exact h d (by omega) ⟨ih (by omega), h1⟩
  have h1 : 0 / 2 ^ (L - L) = x / 2 ^ (L - L) := this L le_rfl
  rw [Nat.sub_self] at h1; simp at h1; exact h0 h1.symm

theorem stepD {q m : Nat} (hj : 1 ≤ j) (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    pb (fun H : Fin q → Choice => SD (2 ^ j) t m H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t (m + 1) H) +
      q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (64 * 64))) * pb (fun H : Fin (q + 1) → Choice => SD (2 ^ j) t (m + 1) H) := by
  let P (H : Fin q → Choice) : Prop := SD (2 ^ j) t m H ∧ ¬ opened (2 ^ j) (Set.range H) m 0 ∧ ¬ opened (2 ^ j) (Set.range H) (m + 1) 0
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr 208) (ao 2 1) (fun r _ => r = m ∨ r = m + 1) no2 H ∧
    ∀ r, 2 ≤ r → r < m → opened (2 ^ j) (Set.range H) r 0 ∨ opened (2 ^ j) (Set.range H) (r + 1) 0
  -- round of slot `y`: 7 slots for the siblings of round `m`, 7 for round `m + 1`
  let M (y : Fin 14) : Nat := if y.val < 7 then m else m + 1
  let v (y : Fin 14) : Nat := if y.val < 7 then y.val + 1 else y.val - 6
  have hv : ∀ y, 0 < v y ∧ v y < 8 := fun y => by have := y.2; simp only [v]; split_ifs <;> omega
  have hMr : ∀ y, 2 ≤ M y ∧ M y ≤ 13 := fun y => by simp only [M]; split_ifs <;> omega
  have hMv : ∀ y y', M y = M y' → v y = v y' → y = y' := fun y y' h h' => by
    have := y.2; have := y'.2
    simp only [M, v] at h h'
    refine Fin.ext ?_
    split_ifs at h h' <;> omega
  have hM2 : ∀ y, M y = m ∨ M y = m + 1 := fun y => by simp only [M]; split_ifs <;> simp
  have sib : ∀ H, P H → ∀ r, r = m ∨ r = m + 1 → ∀ x, 0 < x ∧ x < 8 → ∃ i, owner (2 ^ j) (H i) (r + 1) = x ∧ owner (2 ^ j) (H i) r ≠ 0 := by
    intro H ⟨hH, h1, h2⟩ r hr x hx
    have hn : ∀ i, owner (2 ^ j) (H i) r ≠ 0 := fun i hi => by
      rcases hr with rfl | rfl
      · exact h1 (op_iff.mpr ⟨i, hi⟩)
      · exact h2 (op_iff.mpr ⟨i, hi⟩)
    have hL := roundL_mid (r := r) (by omega) (by omega)
    have hx' : x < 2 ^ roundL r := by rw [hL]; exact hx.2
    obtain ⟨d, hd, hb⟩ := blk_ex hx' (by omega)
    rcases hH.1.1 r (by omega) d hd with h | ⟨i, hi, -⟩ | ⟨-, h⟩
    · exact h.elim
    · exact absurd hi (hn i)
    · have h3 := (h x hx' hb).resolve_left id
      have h4 : opened (2 ^ j) (Set.range H) (r + 1) x := by
        split_ifs at h3 with hp
        · exact h3
        · have : r + 1 = 14 := by
            by_contra h5; exact hp ⟨by omega, by omega⟩
          rw [this] at h3 ⊢; exact h3
      obtain ⟨i, hi⟩ := op_iff.mp h4
      exact ⟨i, hi, hn i⟩
  have h1 : pb P ≤ (q.descFactorial 14 / 512 ^ 14 : ℚ) * pb P' := by
    have := slots_le (q := q) (k := 14) (fun _ => 512) (fun y => mk (M y + 1)) (fun y c => owner (2 ^ j) c (M y + 1) = v y ∧ owner (2 ^ j) c (M y) ≠ 0) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [prod_const, card_univ, Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
    · intro H hH y; exact sib H hH (M y) (hM2 y) (v y) (hv y)
    · intro y y' c h h'
      have key : ∀ y y', owner (2 ^ j) c (M y + 1) = v y → owner (2 ^ j) c (M y' + 1) = v y' → M y = m → M y' = m + 1 → False := fun y y' h h' e e' => by
        have := (dig3 (2 ^ j) c (r := m + 1) (by omega) (by omega)).1
        rw [e] at h; rw [e'] at h'
        have := hv y; have := hv y'; omega
      rcases hM2 y with e | e <;> rcases hM2 y' with e' | e'
      · exact hMv y y' (by omega) (by rw [← h.1, ← h'.1, e, e'])
      · exact (key y y' h.1 h'.1 e e').elim
      · exact (key y' y h'.1 h.1 e' e).elim
      · exact hMv y y' (by omega) (by rw [← h.1, ← h'.1, e, e'])
    · intro y c c' e e' h h' he he' heq
      have := hMr y
      exact read_off (by omega) (by omega) he he' h.1 h'.1 heq
    · rintro H ⟨⟨hH, hc⟩, h1, h2⟩ G hG
      let Rel (r o : Nat) : Prop := RelD m r o ∧ RelD (m + 1) r o
      have hk : ∀ i, Kp (2 ^ j) t (fun r _ => r = m ∨ r = m + 1) Rel (H i) (G i) := fun i => by
        rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']
          have := kpD ht (hMr y).1 (hMr y).2 (hv y) he h.1 h.2
          refine this.mono (fun r d h => ?_) fun r o h => ?_
          · have := hM2 y; omega
          · rcases hM2 y with e | e <;> rw [e]
            · exact h.1
            · exact h.2
      refine ⟨Cv.keep (Rel := Rel) 14 hH hk (fun r hr hr' => by omega) ?_, fun r hr hr' => ?_⟩
      · intro r hr d hd hl ha x hx hbk
        have h16 := L16 r
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have r1 : r = 1 → x < 8 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 1) (by by_contra h3; exact ha (.inr ⟨rfl, by omega⟩)) hbk
        have r0 : r = 0 → x < 4 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 2) (by by_contra h3; exact ha (.inl ⟨rfl, by omega⟩)) hbk
        have x8 : x < 8 := by
          by_cases h : 2 ≤ r
          · exact h8 h
          · by_cases h' : r = 0
            · have := r0 h'; omega
            · exact r1 (by omega)
        refine .inr ⟨⟨⟨x8, fun h => r0 (by omega), by omega⟩, ⟨x8, fun h => r0 (by omega), by omega⟩⟩, ?_⟩
        by_cases h : r = 13
        · exact .inr (by omega)
        · exact .inl ⟨by omega, fun h => by omega⟩
      · have mv : ∀ r, 2 ≤ r → r ≤ m → opened (2 ^ j) (Set.range H) r 0 → opened (2 ^ j) (Set.range G) r 0 := fun r a b h => by
          obtain ⟨i, hi⟩ := op_iff.mp h
          exact op_iff.mpr ⟨i, (hk i).rel r 0 (by omega) (by omega) ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩ hi⟩
        exact (hc r hr hr').imp (mv r hr (by omega)) (mv (r + 1) (by omega) (by omega))
  have h2 : pb P' ≤ (512 * (8 * 8 * (64 * 64)) : Nat) * pb (fun H : Fin (q + 1) → Choice => SD (2 ^ j) t (m + 1) H) := by
    refine fresh_le _ (card_same2 hj m t hm hm') _ _ fun H f hH hf => ⟨?_, fun r hr hr' => ?_⟩
    · refine Cv.fill hH.1 (fun _ _ _ _ _ _ _ h => .inl h) (fun r d h => .inl h) (fun r hr d _ h => ?_) (fun _ _ _ _ h => h.elim)
      rcases h with rfl | rfl
      · exact ⟨hf.1, meets_sameW ht hf.2.1 hf.2.2.2.1⟩
      · refine ⟨?_, meets_sameW ht hf.2.2.1 hf.2.2.2.2⟩
        rw [owner_succ _ _ (by omega), hf.1, hf.2.1, child0 _ _ (by positivity)]
    · by_cases h : r = m
      · subst h; exact .inl (op_iff.mpr ⟨0, by simpa using hf.1⟩)
      · have mv : ∀ r, opened (2 ^ j) (Set.range H) r 0 → opened (2 ^ j) (Set.range (Fin.cons f H : Fin (q + 1) → Choice)) r 0 := fun r h => by
          obtain ⟨i, hi⟩ := op_iff.mp h
          exact op_iff.mpr ⟨i.succ, by simpa using hi⟩
        exact (hH.2 r hr (by omega)).imp (mv r) (mv (r + 1))
  have h3 : pb (fun H : Fin q → Choice => SD (2 ^ j) t m H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t (m + 1) H) + pb P := pb_or fun H hH => by
    by_cases h : opened (2 ^ j) (Set.range H) m 0 ∨ opened (2 ^ j) (Set.range H) (m + 1) 0
    · refine .inl ⟨hH.1, fun r hr hr' => ?_⟩
      by_cases h' : r = m
      · rw [h']; exact h
      · exact hH.2 r hr (by omega)
    · push Not at h; exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial 14 / 512 ^ 14)
  push_cast at h4
  linarith

/-! ### Both ends of the chain -/

theorem St.of_covered {U : Nat} (ht : Zt t) {H : ι → Choice} (h : covered U (Set.range H) t) : St U t 0 0 0 H := by
  refine ⟨fun r hr d hd => .inr ?_, fun d hd => ?_⟩
  · rcases h.1 r hr d hd with ⟨_, ⟨i, rfl⟩, h1, h2⟩ | h1
    · exact .inl ⟨i, by rw [h1, ht.owner _ _ (by omega)], h2⟩
    · refine .inr ⟨fun h => by unfold ao at h; omega, fun x hx hb => .inr ?_⟩
      rw [if_neg fun h => by have := h.1; omega]
      rw [ht.leaf, ht.owner _ _ (by omega)] at h1
      have := h1 x hx hb.1 hb.2
      rwa [child0 _ _ hx] at this
  · obtain ⟨_, ⟨i, rfl⟩, h1, h2⟩ := h.2 d hd
    exact ⟨i, by rw [h1, ht.owner _ _ (by omega)], h2⟩

theorem SD.direct {U : Nat} (ht : Zt t) {H : ι → Choice} (h : SD U t 13 H) : coveredD U (Set.range H) t := by
  have o1 : opened U (Set.range H) 1 0 := by
    rcases h.1.1 1 (by omega) 0 (by rw [roundL_lo (by omega)]; omega) with h1 | ⟨i, h1, -⟩ | ⟨h1, -⟩
    · exact h1.elim
    · exact op_iff.mpr ⟨i, h1⟩
    · exact absurd (.inr ⟨rfl, by omega⟩) h1
  refine ⟨fun r hr => ⟨fun d hd => ?_, ?_⟩, fun d hd => ?_⟩
  · rcases h.1.1 r hr d hd with h1 | ⟨i, h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.elim
    · exact .inl ⟨_, ⟨i, rfl⟩, by rw [h1, ht.owner _ _ (by omega)], h2⟩
    · refine .inr fun x hx a b => ?_
      rw [ht.leaf] at a b
      rw [ht.owner _ _ (by omega), child0 _ _ hx]
      have h3 := (h2 x hx ⟨a, b⟩).resolve_left id
      split_ifs at h3 with hp
      · exact h3
      · have h16 := L16 r
        have : r = 13 ∨ (r = 1 ∧ x = 8) := by
          by_contra h5; push Not at h5; exact hp ⟨by omega, fun h => h5.2 h.1 h.2⟩
        rcases this with rfl | ⟨rfl, rfl⟩
        · exact h3
        · exfalso
          rw [roundL_lo (by omega)] at a b
          have h6 := blk_lt (⟨a, b⟩ : blk 4 d 8)
          refine h1 (.inr ⟨rfl, ?_⟩)
          by_contra h7
          have : 2 ^ (4 - d) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
  · rw [ht.owner _ _ (by omega), ht.owner _ _ (by omega)]
    by_cases h0 : r = 0
    · subst h0; exact .inr o1
    by_cases h1 : r = 1
    · subst h1; exact .inl o1
    by_cases h13 : r = 13
    · subst h13
      obtain ⟨i, hi, -⟩ := h.1.2 0 (by omega)
      exact .inr (op_iff.mpr ⟨i, hi⟩)
    · exact h.2 r (by omega) (by omega)
  · obtain ⟨i, h1, h2⟩ := h.1.2 d hd
    exact ⟨_, ⟨i, rfl⟩, by rw [h1, ht.owner _ _ (by omega)], h2⟩

end ShrincsGolfCandidate.CodeW.Fire
