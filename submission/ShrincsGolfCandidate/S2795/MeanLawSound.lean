import ShrincsGolfCandidate.S2795.MeanFinal
import ShrincsGolfCandidate.S2795.MeanLawProg
set_option debug.skipKernelTC true

/-! # The law program is correct (`MeanLawSound.lean`) -/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

theorem nth_eq {α : Type} (d : α) : ∀ (l : List α) (n : ℕ), nth d l n = l.getD n d
  | [], n => by rw [List.getD_nil]; rfl
  | a :: l, 0 => rfl
  | a :: l, n + 1 => by rw [List.getD_cons_succ, ← nth_eq d l n]; rfl

theorem bt_iff {m j : ℕ} : bt m j = true ↔ m / 2 ^ j % 2 = 1 := iff_of_eq Nat.beq_eq
theorem ag_iff {L j x : ℕ} : ag L j x = true ↔ agr L j 0 x := by
  refine (iff_of_eq Nat.beq_eq).trans ?_
  unfold agr; rw [Nat.zero_div]; exact eq_comm

/-- Levels of a mask. -/
def bs (K m : ℕ) : Finset ℕ := (range K).filter fun j => m / 2 ^ j % 2 = 1

theorem bt_big {K m j : ℕ} (hm : m < 2 ^ K) (hj : K ≤ j) : ¬ m / 2 ^ j % 2 = 1 := by
  rw [Nat.div_eq_of_lt (hm.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]; simp

theorem tz_iff {K L m x : ℕ} {w v : List ℕ} (hK : K ≤ 4) (hm : m < 2 ^ K) (hv : ∀ j, v.getD j 0 < 99) :
    (∀ j < 4, nth 0 v j < tz L m x w j) ↔ ∀ j ∈ bs K m, ¬ (agr L j 0 x ∧ (¬ agr L (j + 1) 0 x ∨ w.getD j 0 ≤ v.getD j 0)) := by
  have key : ∀ j, nth 0 v j < tz L m x w j ↔ (m / 2 ^ j % 2 = 1 → ¬ (agr L j 0 x ∧ (¬ agr L (j + 1) 0 x ∨ w.getD j 0 ≤ v.getD j 0))) := fun j => by
    rw [← bt_iff, ← ag_iff, ← ag_iff, nth_eq, tz, nth_eq]
    have := hv j
    generalize v.getD j 0 = y at *
    generalize w.getD j 0 = z at *
    cases bt m j <;> cases ag L j x <;> cases h3 : ag L (j + 1) x <;> simp [this, h3]
  simp only [key, bs, mem_filter, mem_range]
  exact ⟨fun h j hj => h j (by omega) hj.2, fun h j _ hb => h j ⟨by by_contra h'; exact bt_big hm (not_lt.mp h') hb, hb⟩⟩

theorem nw_eq (a b c d : ℕ) : ∀ wl : List (List ℕ), nw wl a b c d = wl.countP fun v => decide (nth 0 v 0 < a ∧ nth 0 v 1 < b ∧ nth 0 v 2 < c ∧ nth 0 v 3 < d)
  | [] => rfl
  | v :: wl => by
    have hb : ∀ x y : ℕ, Nat.ble (Nat.succ x) y = decide (x < y) := fun x y => by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, Nat.succ_le_iff]
    have e : nw (v :: wl) a b c d = cond (Nat.ble (Nat.succ (nth 0 v 0)) a) (cond (Nat.ble (Nat.succ (nth 0 v 1)) b) (cond (Nat.ble (Nat.succ (nth 0 v 2)) c)
      (cond (Nat.ble (Nat.succ (nth 0 v 3)) d) (Nat.succ (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d)) (nw wl a b c d) := rfl
    rw [e, List.countP_cons, ← nw_eq a b c d wl, hb, hb, hb, hb]
    by_cases h0 : nth 0 v 0 < a <;> by_cases h1 : nth 0 v 1 < b <;> by_cases h2 : nth 0 v 2 < c <;> by_cases h3 : nth 0 v 3 < d <;> simp [h0, h1, h2, h3]

theorem card_list (P : List ℕ → Prop) [DecidablePred P] : ∀ l : List (List ℕ), ((range l.length).filter fun v => P (l.getD v [])).card = l.countP fun v => decide (P v)
  | [] => rfl
  | a :: l => by
    rw [card_filter, List.length_cons, sum_range_succ', List.countP_cons, ← card_list P l, card_filter]
    simp

/-- Parameters of a round as literals. -/
structure Par (r L mr N : ℕ) (wl : List (List ℕ)) : Prop where
  hL : roundL r = L
  hm : ml (r + 1) = mr
  hN : roundN r = N
  hw : words r = wl
  len : wl.length = N
  d99 : ∀ v ∈ wl, ∀ d ∈ v, d < 99

theorem Par.lt {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (v j : ℕ) : (wl.getD v []).getD j 0 < 99 := by
  rcases Nat.lt_or_ge v wl.length with hv | hv
  · have e : wl.getD v [] = wl[v] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
    rw [e]
    rcases Nat.lt_or_ge j wl[v].length with hj | hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h.d99 _ (List.getElem_mem hv) _ (List.getElem_mem hj)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; norm_num
  · have e : wl.getD v [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv]; rfl
    rw [e]; simp

section
attribute [local instance 10] Classical.propDecidable

theorem nh_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hL : L ≤ 4) {m : ℕ} (hm : m < 2 ^ L) (w x : ℕ) :
    ∑ v : Fin (roundN r), ind ℤ (nm r (bs L m) w x v) = (nh L wl m w x : ℕ) := by
  have e1 : nh L wl m w x = ((range wl.length).filter fun v => ∀ j < 4, nth 0 (wl.getD v []) j < tz L m x (nth [] wl w) j).card := by
    rw [card_list fun v => ∀ j < 4, nth 0 v j < tz L m x (nth [] wl w) j]
    change nw wl _ _ _ _ = _
    rw [nw_eq]
    congr 1; funext v
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ j hj; interval_cases j <;> assumption
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  rw [e1, card_filter, h.len, ← h.hN, ← Fin.sum_univ_eq_sum_range (fun v => if ∀ j < 4, nth 0 (wl.getD v []) j < tz L m x (nth [] wl w) j then 1 else 0)]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  unfold ind
  refine if_congr ?_ rfl rfl
  rw [tz_iff hL hm (h.lt v), nm, nth_eq]
  unfold mt dgt digitsOf
  rw [h.hL, h.hw]

/-! ### The owner part -/

/-- Values of hit, near miss, far miss. -/
noncomputable def mz : Fin 4 → ℤ := ![(XX : ℤ), 0, (EE : ℤ), 1]
noncomputable def mw (mr x : ℕ) : ℤ := if x = 0 then (XX : ℤ) else if x % mr = 0 then (EE : ℤ) else 1

theorem mz_nt {r mr : ℕ} (h : ml (r + 1) = mr) {c : Fin 4} (hc : c ≤ 1) (x : ℕ) : mz (nt r c 0 x) = mw mr x := by
  rw [(nt01 r hc x).1]
  unfold nt mw mz
  rw [h, Nat.zero_mod]
  split_ifs <;> simp

theorem al_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hL : L ≤ 4) {m : ℕ} (hm : m < 2 ^ L) (w : ℕ) :
    al r mz w (bs L m) = (lf (nh L wl m w 0) (ns L mr wl true m w) (ns L mr wl false m w) : ℕ) := by
  obtain rfl : roundL r = L := h.hL
  have e1 : al r mz w (bs (roundL r) m) = ∑ x ∈ range (2 ^ roundL r), (nh (roundL r) wl m w x : ℤ) * mw mr x := by
    rw [al, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun x => (nh (roundL r) wl m w x : ℤ) * mw mr x) (2 ^ roundL r)]
    refine sum_congr rfl fun x _ => ?_
    rw [← nh_eq h hL hm w x, sum_mul]
    exact sum_congr rfl fun v _ => by rw [mz_nt h.hm (by decide)]
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ roundL r = n + 1 := ⟨2 ^ roundL r - 1, by have := Nat.one_le_two_pow (n := roundL r); omega⟩
  have e2 : ∀ z, ns (roundL r) mr wl z m w = ∑ x ∈ range n, cond (Nat.beq ((x + 1) % mr) 0) (cond z (nh (roundL r) wl m w (x + 1)) 0) (cond z 0 (nh (roundL r) wl m w (x + 1))) := fun z => by
    unfold ns; rw [sumN_eq, show Nat.pred (Nat.pow 2 (roundL r)) = n from by change 2 ^ roundL r - 1 = n; omega]; rfl
  change _ = ((nh (roundL r) wl m w 0 * XX + ns (roundL r) mr wl true m w * EE + ns (roundL r) mr wl false m w : ℕ) : ℤ)
  rw [e1, hn, sum_range_succ', e2, e2]
  push_cast
  rw [sum_mul, add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold mw
  rw [if_neg x.succ_ne_zero]
  by_cases hx : (x + 1) % mr = 0
  · rw [if_pos hx, hx]; simp
  · have : Nat.beq ((x + 1) % mr) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hx
    rw [if_neg hx, this]; simp

/-- Certified numbers of helpless words. -/
def TrOk (L mr N : ℕ) (wl : List (List ℕ)) (tr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ m < 2 ^ L, ∀ i < N, tr m i 0 = nh L wl m i 0 ∧ tr m i 1 = ns L mr wl true m i ∧ tr m i 2 = ns L mr wl false m i

theorem okH_ok {L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ} (h : okH L mr N wl tr = true) : TrOk L mr N wl tr := fun m hm i hi => by
  have := all_eq.mp (all_eq.mp h m hm) i hi
  cases h0 : Nat.beq (tr m i 0) (nh L wl m i 0)
  · rw [h0] at this; exact absurd this (by simp)
  · rw [h0, cond_true] at this
    cases h1 : Nat.beq (tr m i 1) (ns L mr wl true m i)
    · rw [h1] at this; exact absurd this (by simp)
    · rw [h1, cond_true] at this
      exact ⟨Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true this⟩

theorem SA_eq {r L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ} (h : Par r L mr N wl) (hL : L ≤ 4) (ht : TrOk L mr N wl tr) {m : ℕ} (hm : m < 2 ^ L) (k : ℕ) :
    ∑ w : Fin (roundN r), al r mz w (bs L m) ^ k = (SA N tr m k : ℕ) := by
  unfold SA
  rw [sumN_eq, ← h.hN, ← Fin.sum_univ_eq_sum_range (fun i => fn (tr m i 0) fun a => fn (tr m i 1) fun b => fn (tr m i 2) fun c => lp a b c k), Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨h0, h1, h2⟩ := ht m hm w (h.hN ▸ w.isLt)
  rw [al_eq h hL hm, fn_eq, fn_eq, fn_eq, h0, h1, h2, ← Nat.cast_pow]; rfl

/-! ### The group part -/

theorem inD_iff {p y : ℕ} : ∀ {L K : ℕ}, (Nat.rec false (fun j ih => cond (cond (bt p j) (cond (ag L j y) (cond (ag L (Nat.succ j) y) false true) false) false) true ih) K : Bool) = true ↔
    ∃ j < K, p / 2 ^ j % 2 = 1 ∧ agr L j 0 y ∧ ¬ agr L (j + 1) 0 y
  | L, 0 => by simp
  | L, K + 1 => by
    have ih := inD_iff (p := p) (y := y) (L := L) (K := K)
    simp only [← bt_iff, ← ag_iff] at ih ⊢
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, ← ih]
    cases bt p K <;> cases ag L K y <;> cases h3 : ag L (K + 1) y <;> simp [h3]

/-- Leaves `1 .. n` below a sibling node of a level in `p`. -/
noncomputable def Dn (L p n : ℕ) : Finset ℕ := ((range n).filter fun y => inD L p (y + 1) = true).image Nat.succ

theorem mem_Dn {L p n y : ℕ} : y ∈ Dn L p n ↔ 0 < y ∧ y ≤ n ∧ inD L p y = true := by
  unfold Dn; rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_filter, mem_range] at hz; exact ⟨z.succ_pos, hz.1, hz.2⟩
  · rintro ⟨h0, h1, h2⟩; obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'; exact ⟨z, by rw [mem_filter, mem_range]; exact ⟨h1, h2⟩, rfl⟩

theorem Dn_succ (L p n : ℕ) : Dn L p (n + 1) = if inD L p (n + 1) = true then insert (n + 1) (Dn L p n) else Dn L p n := by
  ext y
  split_ifs with h
  · rw [mem_insert, mem_Dn, mem_Dn]
    constructor
    · rintro ⟨a, b, c⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le b) with d | d; exacts [.inr ⟨a, by omega, c⟩, .inl d]
    · rintro (rfl | ⟨a, b, c⟩); exacts [⟨by omega, le_rfl, h⟩, ⟨a, by omega, c⟩]
  · rw [mem_Dn, mem_Dn]
    constructor
    · rintro ⟨a, b, c⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le b) with d | d; exacts [⟨a, by omega, c⟩, absurd (d ▸ c) h]
    · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩

theorem bi_Dn {L p : ℕ} : (bs L p).biUnion (Dv L) = Dn L p (2 ^ L - 1) := by
  ext y
  rw [mem_Dn, mem_biUnion]
  unfold inD
  rw [inD_iff]
  simp only [bs, Dv, mem_filter, mem_range]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨Nat.pos_of_ne_zero fun h => h5 (by rw [h]; rfl), by omega, j, h1, h2, h4, h5⟩
  · rintro ⟨h0, h3, j, h1, h2, h4, h5⟩
    exact ⟨j, ⟨h1, h2⟩, by omega, h4, h5⟩

/-- Near and far leaves among `1 .. n`. -/
def nr (mr n : ℕ) : ℕ := ((range n).filter fun y => (y + 1) % mr = 0).card
def fr (mr n : ℕ) : ℕ := ((range n).filter fun y => ¬ (y + 1) % mr = 0).card

theorem FF_eq {L mr N p b : ℕ} : ∀ (n i j : ℕ), i + nr mr n ≤ Nat.pred (2 ^ L / mr) → j + fr mr n ≤ 2 ^ L - 2 ^ L / mr →
    ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ Y.card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ Y, mw mr y)) ^ b =
      FF L mr N p b n 0 i j - FF L mr N p b n 1 i j
  | 0, i, j, hi, hj => by
    have e0 : Dn L p 0 = ∅ := rfl
    have e1 : FF L mr N p b 0 0 i j = (N * (1 * XX + (Nat.pred (2 ^ L / mr) - i) * EE + (2 ^ L - 2 ^ L / mr - j))) ^ b := rfl
    have e2 : FF L mr N p b 0 1 i j = 0 := rfl
    rw [e0, e1, e2, powerset_empty, sum_singleton, card_empty, sum_empty, pow_zero]
    push_cast [Nat.cast_sub (show i ≤ Nat.pred (2 ^ L / mr) by omega), Nat.cast_sub (show j ≤ 2 ^ L - 2 ^ L / mr by omega)]
    ring
  | n + 1, i, j, hi, hj => by
    rw [Dn_succ]
    have n1 : nr mr (n + 1) = nr mr n + if (n + 1) % mr = 0 then 1 else 0 := by unfold nr; rw [card_filter, card_filter, sum_range_succ]
    have n2 : fr mr (n + 1) = fr mr n + if ¬ (n + 1) % mr = 0 then 1 else 0 := by unfold fr; rw [card_filter, card_filter, sum_range_succ]
    have st : ∀ g, FF L mr N p b (n + 1) g i j = cond (inD L p (n + 1)) (cond (Nat.beq ((n + 1) % mr) 0) (FF L mr N p b n g i j + FF L mr N p b n (1 - g) (i + 1) j)
        (FF L mr N p b n g i j + FF L mr N p b n (1 - g) i (j + 1))) (FF L mr N p b n g i j) := fun _ => rfl
    have ih := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n i j (by omega) (by omega)
    split_ifs with h
    · rw [st, st, h, cond_true, cond_true]
      have hn : n + 1 ∉ Dn L p n := fun h' => by have := (mem_Dn.mp h').2.1; omega
      rw [sum_powerset_insert hn, ih]
      by_cases hm : (n + 1) % mr = 0
      · rw [if_pos hm] at n1
        have ih' := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n (i + 1) j (by omega) (by rw [n2] at hj; omega)
        rw [hm, Nat.beq_refl, cond_true, cond_true]
        have : ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ (insert (n + 1) Y).card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ insert (n + 1) Y, mw mr y)) ^ b =
            -(FF L mr N p b n 0 (i + 1) j - FF L mr N p b n 1 (i + 1) j) := by
          rw [← ih', ← sum_neg_distrib]
          refine sum_congr rfl fun Y hY => ?_
          have hY' : n + 1 ∉ Y := fun h' => hn (mem_powerset.mp hY h')
          rw [card_insert_of_notMem hY', sum_insert hY', show mw mr (n + 1) = EE by unfold mw; rw [if_neg n.succ_ne_zero, if_pos hm], pow_succ]
          push_cast; ring
        rw [this]; push_cast; ring
      · rw [if_pos hm] at n2
        have ih' := FF_eq (L := L) (mr := mr) (N := N) (p := p) (b := b) n i (j + 1) (by rw [n1] at hi; omega) (by omega)
        have hb : Nat.beq ((n + 1) % mr) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm
        rw [hb, cond_false, cond_false]
        have : ∑ Y ∈ (Dn L p n).powerset, (-1 : ℤ) ^ (insert (n + 1) Y).card * ((N : ℤ) * (XX + (Nat.pred (2 ^ L / mr) - i) * EE + ((2 ^ L - 2 ^ L / mr : ℕ) - j) - ∑ y ∈ insert (n + 1) Y, mw mr y)) ^ b =
            -(FF L mr N p b n 0 i (j + 1) - FF L mr N p b n 1 i (j + 1)) := by
          rw [← ih', ← sum_neg_distrib]
          refine sum_congr rfl fun Y hY => ?_
          have hY' : n + 1 ∉ Y := fun h' => hn (mem_powerset.mp hY h')
          rw [card_insert_of_notMem hY', sum_insert hY', show mw mr (n + 1) = 1 by unfold mw; rw [if_neg n.succ_ne_zero, if_neg hm], pow_succ]
          push_cast; ring
        rw [this]; push_cast; ring
    · rw [st, st, Bool.eq_false_iff.mpr h, cond_false, cond_false, ih]

/-- Counts of near and far leaves are right. -/
def CtOk (L mr : ℕ) : Prop := nr mr (2 ^ L - 1) = Nat.pred (2 ^ L / mr) ∧ fr mr (2 ^ L - 1) = 2 ^ L - 2 ^ L / mr

theorem Fp_eq {r L mr N : ℕ} {wl : List (List ℕ)} (h : Par r L mr N wl) (hc : CtOk L mr) (p b : ℕ) :
    ∑ Y ∈ ((bs L p).biUnion (Dv L)).powerset, (-1 : ℤ) ^ Y.card * be r mz Y ^ b = Fp L mr N p b 0 - Fp L mr N p b 1 := by
  obtain rfl : roundL r = L := h.hL
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ roundL r = n + 1 := ⟨2 ^ roundL r - 1, by have := Nat.one_le_two_pow (n := roundL r); omega⟩
  have e1 := FF_eq (L := roundL r) (mr := mr) (N := N) (p := p) (b := b) (2 ^ roundL r - 1) 0 0 (by rw [hc.1]; omega) (by rw [hc.2]; omega)
  change _ = (FF (roundL r) mr N p b (2 ^ roundL r - 1) 0 0 0 : ℤ) - FF (roundL r) mr N p b (2 ^ roundL r - 1) 1 0 0
  rw [← e1, bi_Dn]
  refine sum_congr rfl fun Y hY => ?_
  congr 2
  have hY : Y ⊆ range (2 ^ roundL r) := fun y hy => by have := mem_Dn.mp (mem_powerset.mp hY hy); rw [mem_range]; omega
  have t1 : ∑ x ∈ range (2 ^ roundL r), mw mr x = XX + (Nat.pred (2 ^ roundL r / mr) : ℤ) * EE + (2 ^ roundL r - 2 ^ roundL r / mr : ℕ) := by
    rw [← hc.1, ← hc.2, hn, sum_range_succ', Nat.add_sub_cancel, nr, fr, card_filter, card_filter]
    push_cast
    rw [sum_mul, add_assoc, ← sum_add_distrib, add_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold mw; rw [if_neg x.succ_ne_zero]; split_ifs <;> simp
  have t2 : be r mz Y = N * ∑ x ∈ range (2 ^ roundL r) \ Y, mw mr x := by
    rw [be, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, h.hN, Fin.sum_univ_eq_sum_range (fun x => ind ℤ (x ∉ Y) * mz (nt r 1 0 x)) (2 ^ roundL r), sdiff_eq_filter, sum_filter]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mz_nt h.hm le_rfl]; unfold ind; split_ifs <;> simp
  rw [t2]
  congr 1
  rw [← sum_sdiff hY] at t1
  push_cast at t1 ⊢
  linarith

/-! ### Both parts -/

theorem masks : ∀ L ∈ [3, 4], (range L).powerset = (range (2 ^ L)).image (bs L) ∧ (∀ m < 2 ^ L, ∀ p < 2 ^ L, bs L m = bs L p → m = p) ∧
    ∀ m < 2 ^ L, ∀ p < 2 ^ L, (bs L p ⊆ bs L m ↔ m &&& p = p) ∧ (bs L p ⊆ bs L m → (bs L m \ bs L p).card % 2 = (pc m + pc p) % 2) := by decide +kernel

theorem sum_masks {L : ℕ} (hL : L ∈ [3, 4]) (f : Finset ℕ → ℤ) : ∑ J ∈ (range L).powerset, f J = ∑ m ∈ range (2 ^ L), f (bs L m) := by
  rw [(masks L hL).1, sum_image fun m hm p hp e => (masks L hL).2.1 m (by simpa using hm) p (by simpa using hp) e]

theorem sgn_mod (n : ℕ) : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact (Nat.even_iff.mpr h).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

variable {r L mr N : ℕ} {wl : List (List ℕ)} {tr : ℕ → ℕ → ℕ → ℕ}

theorem TA_eq (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) {p : ℕ} (hp : p < 2 ^ L) (k : ℕ) :
    ∑ m ∈ range (2 ^ L), (if bs L p ⊆ bs L m then (-1 : ℤ) ^ (bs L m \ bs L p).card * ∑ w : Fin (roundN r), al r mz w (bs L m) ^ k else 0) =
      TA L N tr 0 p k - TA L N tr 1 p k := by
  have hL4 : L ≤ 4 := by rcases List.mem_pair.mp hL with rfl | rfl <;> norm_num
  have e : ∀ g, TA L N tr g p k = ∑ m ∈ range (2 ^ L), cond (Nat.beq (m &&& p) p) (cond (Nat.beq ((pc m + pc p) % 2) g) (SA N tr m k) 0) 0 := fun g => by
    unfold TA; rw [sumN_eq]; rfl
  rw [e, e]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  obtain ⟨m1, m2⟩ := (masks L hL).2.2 m hm p hp
  by_cases hs : bs L p ⊆ bs L m
  · rw [if_pos hs, SA_eq h hL4 ht hm, sgn_mod, m2 hs, m1.mp hs, Nat.beq_refl, cond_true, cond_true]
    rcases Nat.mod_two_eq_zero_or_one (pc m + pc p) with h0 | h0 <;> rw [h0] <;> simp
  · have hb : Nat.beq (m &&& p) p = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => hs (m1.mpr h)
    rw [if_neg hs, hb]; simp

/-- Outcomes over all words. -/
noncomputable def Cn (r a b x e : ℕ) : ℕ := ∑ w : Fin (roundN r), cnt r w a b x e

theorem ZZ_eq (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) (a b : ℕ) :
    ZZ L mr N tr a b = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), Cn r a b x e * EE ^ (24 * x + e) := by
  have k1 : ∑ w : Fin (roundN r), kP r mz w a b = ((∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), Cn r a b x e * EE ^ (24 * x + e) : ℕ) : ℤ) := by
    rw [sum_congr rfl fun w _ => kP_cnt r mz rfl w a b, sum_comm]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_mul, Cn, Nat.cast_sum, pow_add, pow_mul]
    congr 1
  have k2 : ∑ w : Fin (roundN r), kP r mz w a b = ∑ p ∈ range (2 ^ L), ((TA L N tr 0 p a : ℤ) - TA L N tr 1 p a) * (Fp L mr N p b 0 - Fp L mr N p b 1) := by
    have s1 : ∀ w : Fin (roundN r), kP r mz w a b = ∑ m ∈ range (2 ^ L), ∑ p ∈ range (2 ^ L), (if bs L p ⊆ bs L m then
        (-1 : ℤ) ^ (bs L m \ bs L p).card * al r mz w (bs L m) ^ a else 0) * ((Fp L mr N p b 0 : ℤ) - Fp L mr N p b 1) := fun w => by
      rw [kP, trip, h.hL, sum_masks hL]
      refine sum_congr rfl fun m _ => ?_
      have e1 : (bs L m).powerset = (range L).powerset.filter fun P => P ⊆ bs L m := by
        ext P; rw [mem_filter, mem_powerset, mem_powerset]; exact ⟨fun h => ⟨h.trans (filter_subset _ _), h⟩, fun h => h.2⟩
      rw [e1, sum_filter, sum_masks hL]
      refine sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [← Fp_eq h hc p b, mul_sum]
        exact sum_congr rfl fun Y _ => by rw [sgn]; ring
      · rw [zero_mul]
    rw [sum_congr rfl fun w _ => s1 w, sum_comm, sum_congr rfl fun m _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [← TA_eq h hL ht (mem_range.mp hp) a, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_mul]
    congr 1
    split_ifs
    · rw [mul_sum]
    · exact sum_const_zero
  have k3 : ZZ L mr N tr a b = (∑ p ∈ range (2 ^ L), (TA L N tr 0 p a * Fp L mr N p b 0 + TA L N tr 1 p a * Fp L mr N p b 1)) -
      ∑ p ∈ range (2 ^ L), (TA L N tr 0 p a * Fp L mr N p b 1 + TA L N tr 1 p a * Fp L mr N p b 0) := by
    unfold ZZ; rw [sumN_eq, sumN_eq]; rfl
  have k4 := k1.symm.trans k2
  rw [k3]
  refine Nat.sub_eq_of_eq_add ?_
  zify
  zify at k4
  rw [k4, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

/-! ### Rows -/

theorem EE_eq : EE = 2 ^ 320 := rfl

theorem dg2 {s : ℕ} (hs : s < 24) (c : ℕ → ℕ → ℕ) (hc : ∀ x e, c x e < EE) {x e : ℕ} (hx : x ≤ s) (he : e ≤ s) :
    dg EE (∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c x e * EE ^ (24 * x + e)) (24 * x + e) = c x e := by
  open Polynomial in
  have E1 : 1 < EE := by rw [EE_eq]; exact Nat.one_lt_two_pow (by norm_num)
  set p : Polynomial ℕ := ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), Polynomial.monomial (24 * x + e) (c x e) with hp
  have ev : p.eval EE = ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c x e * EE ^ (24 * x + e) := by
    simp only [hp, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have co : ∀ i, p.coeff i = if i / 24 ≤ s ∧ i % 24 ≤ s then c (i / 24) (i % 24) else 0 := fun i => by
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    split_ifs with h
    · rw [sum_eq_single (i / 24), sum_eq_single (i % 24), if_pos (Nat.div_add_mod i 24)]
      · exact fun e' he' hne => if_neg (by omega)
      · exact fun h' => absurd (mem_range.mpr (by omega)) h'
      · exact fun x' _ hne => sum_eq_zero fun e' he' => if_neg (by have := mem_range.mp he'; omega)
      · exact fun h' => absurd (mem_range.mpr (by omega)) h'
    · exact sum_eq_zero fun x' hx' => sum_eq_zero fun e' he' => if_neg (by have := mem_range.mp he'; have := mem_range.mp hx'; omega)
  rw [← ev, dg_eval (by omega) p fun i => by rw [co]; split_ifs; exacts [hc _ _, by omega], co, if_pos (by omega)]
  congr 1 <;> omega

theorem okT_ok {M s D : ℕ} {f : Fam} {l : List (List ℕ)} (hD : 0 < D) (hs : s < 24) (c : Bool → ℕ → ℕ → ℕ) (hc : ∀ z x e, c z x e < EE)
    (hf : ∀ z, f z s = ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), c z x e * EE ^ (24 * x + e)) {p : ℕ → ℕ → ℚ} (hp : ∀ x e, p x e = c (Nat.beq x 0) x e / D)
    (ok : okT M s D f l = true) : RowOk M s p l := by
  unfold okT at ok
  cases h1 : (List.rec true (fun r _ ih => cond (Nat.beq (len r) (Nat.succ s)) ih false) l : Bool)
  · rw [h1] at ok; exact absurd ok (by simp)
  rw [h1, cond_true] at ok
  cases h2 : Nat.ble (List.rec 0 (fun r _ ih => Nat.add (sumL r) ih) l) (Nat.pow 2 (Nat.succ M))
  · rw [h2] at ok; exact absurd ok (by simp)
  rw [h2, cond_true] at ok
  have ln : ∀ l : List ℕ, len l = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, ← ih]; rfl
  have sn : ∀ l : List ℕ, sumL l = l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.sum_cons, ← ih]; rfl
  refine ⟨?_, ?_, fun x hx e he => ?_⟩
  · clear h2 ok
    induction l with
    | nil => simp
    | cons a l ih =>
      change cond (Nat.beq (len a) (Nat.succ s)) _ false = true at h1
      cases h3 : Nat.beq (len a) (Nat.succ s)
      · rw [h3] at h1; exact absurd h1 (by simp)
      rw [h3, cond_true] at h1
      rintro r (_ | ⟨_, hr⟩)
      · rw [← ln]; exact Nat.eq_of_beq_eq_true h3
      · exact ih h1 r hr
  · refine le_trans (le_of_eq ?_) (Nat.le_of_ble_eq_true h2)
    clear h1 h2 ok
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, ← sn]; rfl
  · have o := Nat.le_of_ble_eq_true (all_eq.mp (all_eq.mp ok x (Nat.lt_succ_of_le hx)) e (Nat.lt_succ_of_le he))
    have e1 : (cond (Nat.beq x 0) (f true s) (f false s)) = f (Nat.beq x 0) s := by cases Nat.beq x 0 <;> rfl
    rw [sl_eq, e1, hf, ← EE_eq] at o
    change dg EE _ (24 * x + e) * 2 ^ M ≤ nth 0 (nth [] l e) x * D at o
    rw [dg2 hs _ (hc _) hx he, nth_eq, nth_eq] at o
    rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast o

theorem Cn_le (r a b x e : ℕ) : Cn r a b x e ≤ roundN r * tot r ^ (a + b) := by
  unfold Cn
  refine (sum_le_card_nsmul univ _ (tot r ^ (a + b)) fun w _ => ?_).trans_eq (by simp)
  refine (card_le_univ _).trans_eq ?_
  rw [Fintype.card_fun, card_Ot, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem pr_Cn (r a b x e : ℕ) : pr r a b x e = if a = 0 ∧ x = 0 then 0 else (Cn r a b x e : ℚ) / (roundN r * tot r ^ (a + b)) := by
  unfold pr Cn; push_cast; rfl

/-- Row with `a` owner signatures. -/
theorem rowA (h : Par r L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) {M s a D : ℕ} {l : List (List ℕ)} (hs : s < 24) (ha : a ≤ s)
    (hD : D = N * (2 ^ L * N) ^ s) (hE : D < EE) (ok : okT M s D (fa L mr N tr a) l = true) : RowOk M s (pr r a (s - a)) l := by
  have hD' : D = roundN r * tot r ^ s := by rw [hD, tot, h.hL, h.hN]
  have hs' : a + (s - a) = s := by omega
  have b : ∀ x e, Cn r a (s - a) x e < EE := fun x e => ((Cn_le r a (s - a) x e).trans_eq (by rw [hs', hD'])).trans_lt hE
  refine okT_ok (c := fun z x e => cond (cond z (Nat.beq a 0) false) 0 (Cn r a (s - a) x e)) ?_ hs (fun z x e => ?_) (fun z => ?_) (fun x e => ?_) ok
  · rw [hD']; exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (pow_pos (tot_pos r) _)
  · cases cond z (Nat.beq a 0) false
    · exact b x e
    · exact (Nat.zero_le _).trans_lt (b x e)
  · have e1 := ZZ_eq h hL ht hc a (s - a)
    rw [hs'] at e1
    change cond (cond z (Nat.beq a 0) false) 0 (ZZ L mr N tr a (s - a)) = _
    cases cond z (Nat.beq a 0) false
    · rw [cond_false, e1]; rfl
    · simp
  · rw [pr_Cn, hs', hD']
    by_cases h1 : x = 0 <;> by_cases h2 : a = 0
    · simp [h1, h2]
    · have : Nat.beq a 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
      simp [h1, h2, this]
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp [h1, this]
    · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      simp [h1, this]

/-- Round 0 without a group: all `s` signatures are in the owner. -/
theorem pU_own {w : Fin 4 → ℕ} (h0 : 0 < w 0) (h1 : w 1 = 0) (s : ℕ) : pU w s = pr 0 s (s - s) := by
  funext x e
  have hp : (0 : ℚ) < (w 0 : ℚ) ^ s := by positivity
  rw [pU, h1, sum_eq_single s (fun a ha hne => by rw [zero_pow (by have := mem_range.mp ha; omega)]; simp) (fun h => absurd (mem_range.mpr s.lt_succ_self) h)]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, one_mul, add_zero]
  push_cast; field_simp

/-- Round 0 with 64 owners: owner or group, with equal chances. -/
theorem rowB (h : Par 0 L mr N wl) (hL : L ∈ [3, 4]) (ht : TrOk L mr N wl tr) (hc : CtOk L mr) {w : Fin 4 → ℕ} (h0 : w 0 = 1) (h1 : w 1 = 1) {M s D : ℕ}
    {l : List (List ℕ)} (hs : s < 24) (hD : D = N * (2 * (2 ^ L * N)) ^ s) (hE : D < EE) (ok : okT M s D (fb L mr N tr) l = true) : RowOk M s (pU w s) l := by
  have hD' : D = 2 ^ s * (roundN 0 * tot 0 ^ s) := by rw [hD, tot, h.hL, h.hN, mul_pow 2]; ring
  have T0 : 0 < roundN 0 * tot 0 ^ s := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (pow_pos (tot_pos 0) _)
  have hs' : ∀ a ∈ range (s + 1), a + (s - a) = s := fun a ha => by have := mem_range.mp ha; omega
  set c : Bool → ℕ → ℕ → ℕ := fun z x e => ∑ a ∈ range (s + 1), cond (cond z (Nat.beq a 0) false) 0 (s.choose a * Cn 0 a (s - a) x e) with hcd
  refine okT_ok (c := c) ?_ hs (fun z x e => ?_) (fun z => ?_) (fun x e => ?_) ok
  · rw [hD']; exact Nat.mul_pos (by positivity) T0
  · refine lt_of_le_of_lt ?_ hE
    rw [hD', ← Nat.sum_range_choose, sum_mul]
    refine sum_le_sum fun a ha => ?_
    cases cond z (Nat.beq a 0) false
    · exact Nat.mul_le_mul_left _ ((Cn_le 0 a (s - a) x e).trans_eq (by rw [hs' a ha]))
    · exact Nat.zero_le _
  · unfold fb
    rw [sumN_eq]
    simp only [hcd, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have e1 := ZZ_eq h hL ht hc a (s - a)
    rw [hs' a ha] at e1
    cases cond z (Nat.beq a 0) false
    · change ch s a * ZZ L mr N tr a (s - a) = _
      rw [ch_eq, e1, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun e _ => (mul_assoc _ _ _).symm
    · simp
  · have e1 : ∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * pr 0 a (s - a) x e = (c (Nat.beq x 0) x e : ℚ) / (roundN 0 * tot 0 ^ s : ℕ) := by
      rw [hcd, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun a ha => ?_
      rw [h0, h1, one_pow, one_pow, mul_one, mul_one, pr_Cn, hs' a ha, Nat.cast_mul (roundN 0), Nat.cast_pow]
      generalize (roundN 0 : ℚ) * (tot 0 : ℚ) ^ s = Q
      generalize Cn 0 a (s - a) x e = P
      by_cases h3 : x = 0 <;> by_cases h2 : a = 0
      · simp [h3, h2]
      · have : Nat.beq a 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
        simp [h3, h2, this, mul_div_assoc]
      · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h3
        simp [h3, this, mul_div_assoc]
      · have : Nat.beq x 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h3
        simp [h3, this, mul_div_assoc]
    rw [pU, e1, hD', h0, h1, div_div, Nat.cast_mul (2 ^ s), mul_comm ((2 ^ s : ℕ) : ℚ)]
    push_cast; norm_num

/-! ### Last round -/

theorem masks3 : (range 3).powerset = (range 8).image (bs 3) ∧ (∀ m < 8, ∀ p < 8, bs 3 m = bs 3 p → m = p) ∧ ∀ m < 8, (bs 3 m).card % 2 = pc m % 2 := by decide +kernel

theorem gl_eq {mr : ℕ} {wl : List (List ℕ)} (h : Par 14 2 mr 143 wl) {m : ℕ} (hm : m < 8) (w : ℕ) : gL w (bs 3 m) = gl wl m w := by
  have e0 : gL w (bs 3 m) = ∑ x ∈ range (2 ^ roundL 14), ∑ v ∈ range (roundN 14), if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0 := by
    rw [gL, card_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun x => ∑ v ∈ range (roundN 14), if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun v => if ∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v then 1 else 0)]
  rw [e0, h.hL, gl, sumN_eq, show 2 ^ 2 = 4 from rfl]
  refine sum_congr rfl fun x _ => ?_
  set u := nth [] wl w with hu
  set B : ℕ := Nat.min (tz 2 m x u 1) (cond (cond (bt m 2) (cond (Nat.beq (nth 0 u 2) 0) (ag 2 1 x) false) false) 14 99) with hB
  change _ = nw wl (tz 2 m x u 0) B (tz 2 m x u 2) 99
  rw [nw_eq, ← card_list (fun v => nth 0 v 0 < tz 2 m x u 0 ∧ nth 0 v 1 < B ∧ nth 0 v 2 < tz 2 m x u 2 ∧ nth 0 v 3 < 99), card_filter, h.len, h.hN]
  refine sum_congr rfl fun v _ => if_congr ?_ rfl rfl
  set y := wl.getD v [] with hy
  have y9 : ∀ j, y.getD j 0 < 99 := h.lt v
  have t3 : tz 2 m x u 3 = 99 := by
    have : bt m 3 = false := by rw [← Bool.not_eq_true, bt_iff]; exact bt_big (K := 3) hm le_rfl
    unfold tz; rw [this]; rfl
  have k := tz_iff (K := 3) (L := 2) (m := m) (x := x) (w := u) (v := y) (by norm_num) hm y9
  have k' : (∀ j < 4, nth 0 y j < tz 2 m x u j) ↔ nth 0 y 0 < tz 2 m x u 0 ∧ nth 0 y 1 < tz 2 m x u 1 ∧ nth 0 y 2 < tz 2 m x u 2 ∧ nth 0 y 3 < 99 := by
    constructor
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), t3 ▸ h 3 (by norm_num)⟩
    · rintro ⟨h0, h1, h2, h3⟩ j hj; interval_cases j; exacts [h0, h1, h2, t3.symm ▸ h3]
  have y1 : dgt 14 v 1 = nth 0 y 1 := by rw [nth_eq, dgt, digitsOf, h.hw]
  have y14 : nth 0 y 1 ≤ 14 := by
    rw [← y1]
    rcases Nat.lt_or_ge v (words 14).length with hv | hv
    · have e : digitsOf 14 v = (words 14)[v] := by rw [digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
      have sp := words_spec 14 (by norm_num) _ (List.getElem_mem hv)
      rw [dgt, e]
      exact sp.2.2 1 (by rw [sp.1]; decide)
    · rw [dgt, digitsOf, List.getD_eq_getElem?_getD (l := words 14), List.getElem?_eq_none hv]; simp
  have hs : (∀ j ∈ bs 3 m, ¬ mtL 14 j 0 w x v) ↔ (∀ j ∈ bs 3 m, ¬ (agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0))) ∧
      ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 14) := by
    have m2 : 2 ∈ bs 3 m ↔ m / 2 ^ 2 % 2 = 1 := by rw [bs, mem_filter, mem_range]; exact and_iff_right (by norm_num)
    have mm : ∀ j, mt 14 j 0 w x v ↔ agr 2 j 0 x ∧ (¬ agr 2 (j + 1) 0 x ∨ u.getD j 0 ≤ y.getD j 0) := fun j => by
      unfold mt dgt digitsOf; rw [h.hL, h.hw, hu, hy, nth_eq]
    have u2 : dgt 14 w 2 = nth 0 u 2 := by rw [nth_eq, dgt, digitsOf, h.hw, hu, nth_eq]
    unfold mtL
    rw [u2, y1, show cap 14 1 = 14 from rfl, ← m2]
    simp only [mm, not_or]
    constructor
    · exact fun h => ⟨fun j hj => (h j hj).1, fun ⟨a, b⟩ => (h 2 a).2 ⟨rfl, b⟩⟩
    · rintro ⟨a, b⟩ j hj; exact ⟨a j hj, fun ⟨e, c⟩ => b ⟨e ▸ hj, c⟩⟩
  have hBi : nth 0 y 1 < B ↔ nth 0 y 1 < tz 2 m x u 1 ∧ ¬ (m / 2 ^ 2 % 2 = 1 ∧ nth 0 u 2 = 0 ∧ agr 2 1 0 x ∧ nth 0 y 1 = 14) := by
    rw [hB, ← bt_iff, ← ag_iff, ← Nat.beq_eq (x := nth 0 u 2)]
    change _ < min _ _ ↔ _
    rw [lt_min_iff]
    cases bt m 2 <;> cases Nat.beq (nth 0 u 2) 0 <;> cases ag 2 1 x <;> simp <;> omega
  rw [hs, ← k, k', hBi]
  tauto

theorem last_ok {E mr : ℕ} {wl : List (List ℕ)} {l : List ℕ} (h : Par 14 2 mr 143 wl) (ok : okL E wl l = true) (a : ℕ) (ha : a < 8) : lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E := by
  have o := Nat.le_of_ble_eq_true (all_eq.mp ok a ha)
  change lS wl 0 a * 2 ^ E ≤ nth 0 l a * (143 * 572 ^ a) + lS wl 1 a * 2 ^ E at o
  have e0 : ∀ g, lS wl g a = ∑ i ∈ range 143, ∑ m ∈ range 8, cond (Nat.beq (pc m % 2) g) (gl wl m i ^ a) 0 := fun g => by
    unfold lS; rw [sumN_eq]; refine sum_congr rfl fun i _ => ?_; rw [sumN_eq]; rfl
  have e1 : ∑ w : Fin (roundN 14), ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a = (lS wl 0 a : ℚ) - lS wl 1 a := by
    rw [Fin.sum_univ_eq_sum_range (fun w => ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a), h.hN, e0, e0]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [masks3.1, sum_image fun m hm p hp e => masks3.2.1 m (by simpa using hm) p (by simpa using hp) e, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    have e2 : ((-1 : ℚ)) ^ (bs 3 m).card = ((if (bs 3 m).card % 2 = 0 then 1 else -1 : ℤ) : ℚ) := by rw [← sgn_mod]; push_cast; rfl
    rw [e2, masks3.2.2 m hm, gl_eq h hm]
    rcases Nat.mod_two_eq_zero_or_one (pc m) with h0 | h0 <;> rw [h0] <;> simp
  have e3 : tot 14 = 572 := by rw [tot, h.hL, h.hN]; norm_num
  have o' : (lS wl 0 a : ℚ) * 2 ^ E ≤ nth 0 l a * (143 * 572 ^ a) + lS wl 1 a * 2 ^ E := by exact_mod_cast o
  rw [lastV, e1, e3, h.hN, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

end
end ShrincsGolfCandidate.S2795.Mean
