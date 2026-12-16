-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWBase
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-! # Firewall: shifting leaf choices by XOR (`CodeWFireAct.lean`, copy of `S2795/FireAct.lean`)

Owners are strings of leaf bits, so they are linear over XOR. `act s c` shifts the owner and leaf bits of `c` by those of `s` and
keeps the words of `c`. `mk R e` shifts the owner of round `R` by `e` and touches no owner before round `R - 2` or after `R + 2`. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

theorem roundL_le (r : Nat) : 2 ≤ roundL r ∧ roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
theorem roundL_lo {r : Nat} (h : r < 2) : roundL r = 4 := by unfold roundL; simp [h]
theorem roundL_mid {r : Nat} (h : 2 ≤ r) (h' : r < 14) : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h']

def fx {n : Nat} (a b : Fin (2 ^ n)) : Fin (2 ^ n) := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.2 b.2⟩
theorem fx_val {n : Nat} (a b : Fin (2 ^ n)) : (fx a b).val = a.val ^^^ b.val := rfl
theorem fx_fx {n : Nat} (a b : Fin (2 ^ n)) : fx a (fx a b) = b := Fin.ext (by simp [fx_val])

/-- Shift owner and leaf bits of `c` by those of `s`. -/
def act (s c : Choice) : Choice where
  u := fx (n := 6) s.u c.u
  lf r := fx (s.lf r) (c.lf r)
  wd := c.wd

theorem act_act (s c : Choice) : act s (act s c) = c := by
  cases c with
  | mk u l w =>
    have h1 : fx (n := 6) s.u (fx (n := 6) s.u u) = u := fx_fx (n := 6) s.u u
    have h2 : (fun r => fx (s.lf r) (fx (s.lf r) (l r))) = l := funext fun r => fx_fx _ _
    simp only [act, h1, h2]

theorem act_inj (s : Choice) : Function.Injective (act s) := fun a b h => by rw [← act_act s a, h, act_act]

theorem leaf_act (s c : Choice) (r : Nat) : (act s c).leaf r = s.leaf r ^^^ c.leaf r := by
  unfold Choice.leaf; split_ifs <;> simp [act, fx_val]

theorem digit_act (s c : Choice) (r d : Nat) : (act s c).digit r d = c.digit r d := rfl

theorem leaf_lt (c : Choice) (r : Nat) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; split_ifs with h
  · exact (c.lf ⟨r, h⟩).2
  · positivity

theorem two_xor (L a b x y : Nat) (hx : x < 2 ^ L) (hy : y < 2 ^ L) :
    (a ^^^ b) * 2 ^ L + (x ^^^ y) = (a * 2 ^ L + x) ^^^ (b * 2 ^ L + y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, mul_comm, mul_comm a, mul_comm b, Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hx hy),
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy]
  split_ifs <;> simp [Nat.testBit_xor]

theorem child_xor (r a b x y : Nat) (hx : x < 2 ^ roundL r) (hy : y < 2 ^ roundL r) :
    child r (a ^^^ b) (x ^^^ y) = child r a x ^^^ child r b y := by
  unfold child
  rw [two_xor _ _ _ _ _ hx hy]
  exact Nat.xor_mod_two_pow (n := 9)

theorem owner_zero (U : Nat) (c : Choice) : owner U c 0 = c.u.val % U := rfl
theorem owner_succ (U : Nat) (c : Choice) {r : Nat} (h : r < 15) : owner U c (r + 1) = child r (owner U c r) (c.leaf r) := by
  simp [owner, Choice.leaf, h]

theorem owner_act {j : Nat} (s c : Choice) : ∀ r ≤ 15, owner (2 ^ j) (act s c) r = owner (2 ^ j) s r ^^^ owner (2 ^ j) c r
  | 0, _ => by rw [owner_zero, owner_zero, owner_zero]; exact Nat.xor_mod_two_pow
  | r + 1, h => by
    rw [owner_succ _ _ h, owner_succ _ _ h, owner_succ _ _ h, owner_act s c r (by omega), leaf_act,
      child_xor _ _ _ _ _ (leaf_lt _ _) (leaf_lt _ _)]

theorem owner_lt (U : Nat) (c : Choice) {r : Nat} (h : 0 < r) : owner U c r < 512 := by
  cases r with
  | zero => omega
  | succ r => unfold owner; split_ifs
              · exact Nat.mod_lt _ (by decide)
              · decide

/-! ### Shifts of one owner -/

/-- Shift the owner of round `R` by `e`: its own bits are the leaves of the last rounds before `R` (and `u` for `R ≤ 2`). -/
def mk (R e : Nat) : Choice where
  u := Fin.ofNat 64 (if R = 1 then e / 16 else if R = 2 then e / 256 else 0)
  lf r := Fin.ofNat _ (if r.val + 1 = R then e % 2 ^ roundL r else if r.val + 2 = R then e / 2 ^ roundL (r + 1)
    else if r.val + 3 = R then e / 2 ^ (roundL (r + 1) + roundL (r + 2)) else 0)
  wd _ := 0

theorem mk_leaf (R e r : Nat) (hr : r < 15) : (mk R e).leaf r = (if r + 1 = R then e % 2 ^ roundL r else if r + 2 = R then e / 2 ^ roundL (r + 1)
    else if r + 3 = R then e / 2 ^ (roundL (r + 1) + roundL (r + 2)) else 0) % 2 ^ roundL r := by
  simp [Choice.leaf, hr, mk, Fin.ofNat]

theorem owner_next (U : Nat) (c : Choice) {r : Nat} (h : r < 15) (L : Nat) (hL : roundL r = L) :
    owner U c (r + 1) = (owner U c r * 2 ^ L + c.leaf r) % 512 ∧ c.leaf r < 2 ^ L := by
  subst hL; exact ⟨owner_succ U c h, leaf_lt c r⟩

/-- Owners of `c` in consecutive rounds, for arithmetic. -/
theorem step3 (U : Nat) (c : Choice) {r : Nat} (h : 2 ≤ r) (h' : r < 14) :
    owner U c (r + 1) = (owner U c r * 8 + c.leaf r) % 512 ∧ c.leaf r < 8 := owner_next U c (by omega) 3 (roundL_mid h h')
theorem step4 (U : Nat) (c : Choice) {r : Nat} (h : r < 2) :
    owner U c (r + 1) = (owner U c r * 16 + c.leaf r) % 512 ∧ c.leaf r < 16 := owner_next U c (by omega) 4 (roundL_lo h)

/-- The same, digit by digit. -/
theorem dig3 (U : Nat) (c : Choice) {r : Nat} (h : 2 ≤ r) (h' : r < 14) :
    owner U c (r + 1) / 8 = owner U c r % 64 ∧ owner U c (r + 1) % 8 = c.leaf r ∧ c.leaf r < 8 := by
  have := step3 U c h h'; omega
theorem dig4 (U : Nat) (c : Choice) {r : Nat} (h : r < 2) :
    owner U c (r + 1) / 16 = owner U c r % 32 ∧ owner U c (r + 1) % 16 = c.leaf r ∧ c.leaf r < 16 := by
  have := step4 U c h; omega

theorem mk_early {U : Nat} (R e : Nat) : ∀ r, r + 3 ≤ R → R ≤ 14 → owner U (mk R e) r = 0
  | 0, h, h' => by
    have : (mk R e).u = 0 := by simp [mk, show R ≠ 1 by omega, show R ≠ 2 by omega]
    rw [owner_zero, this]; exact Nat.zero_mod _
  | r + 1, h, h' => by
    rw [owner_succ _ _ (by omega), mk_early R e r (by omega) h', mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [child]

/-- Effect of `mk R e` on all owners, for `5 ≤ R`. -/
theorem mk_hi {U R e : Nat} (he : e < 512) (h : 4 ≤ R) (h' : R ≤ 14) :
    (∀ r, r + 3 ≤ R → owner U (mk R e) r = 0) ∧ owner U (mk R e) (R - 2) = e / 64 ∧ owner U (mk R e) (R - 1) = e / 8 ∧ owner U (mk R e) R = e := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 3 := ⟨R - 3, by omega⟩
  have h0 := mk_early (U := U) (k + 3) e k (by omega) h'
  have l0 : (mk (k + 3) e).leaf k = e / 64 := by
    rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, roundL_mid (r := k + 1) (by omega) (by omega),
      roundL_mid (r := k + 2) (by omega) (by omega)]
    have := (roundL_le k).1
    have h3 : 3 ≤ roundL k := by unfold roundL; split_ifs <;> omega
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : e / 2 ^ (3 + 3) < 2 ^ 3) (Nat.pow_le_pow_right (by decide) h3))
  have l1 : (mk (k + 3) e).leaf (k + 1) = e / 8 % 8 := by
    rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_pos rfl, roundL_mid (r := k + 1 + 1) (by omega) (by omega), roundL_mid (r := k + 1) (by omega) (by omega)]
    rfl
  have l2 : (mk (k + 3) e).leaf (k + 2) = e % 8 := by
    rw [mk_leaf _ _ _ (by omega), if_pos rfl, roundL_mid (r := k + 2) (by omega) (by omega)]; omega
  have e1 : owner U (mk (k + 3) e) (k + 1) = e / 64 := by
    rw [owner_succ _ _ (by omega), h0, l0]; unfold child; omega
  have s1 := (step3 U (mk (k + 3) e) (r := k + 1) (by omega) (by omega)).1
  have s2 := (step3 U (mk (k + 3) e) (r := k + 2) (by omega) (by omega)).1
  rw [l1, e1] at s1
  rw [l2, s1] at s2
  refine ⟨fun r hr => mk_early _ _ r hr h', e1, ?_, ?_⟩
  · show owner U (mk (k + 3) e) (k + 2) = _; rw [s1]; omega
  · rw [s2]; omega

/-- After round `R` the shift moves out of the owner in three rounds. -/
theorem mk_late {U R e : Nat} (h : 2 ≤ R) (h0 : owner U (mk R e) R = e) :
    (R + 1 ≤ 14 → owner U (mk R e) (R + 1) = e % 64 * 8) ∧ (R + 2 ≤ 14 → owner U (mk R e) (R + 2) = e % 8 * 64) ∧
    ∀ j, R + 3 + j ≤ 14 → owner U (mk R e) (R + 3 + j) = 0 := by
  have l (r : Nat) (h1 : R ≤ r) (h2 : r < 15) : (mk R e).leaf r = 0 := by
    rw [mk_leaf _ _ _ h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]
  have a1 : R + 1 ≤ 14 → owner U (mk R e) (R + 1) = e % 64 * 8 := fun h1 => by
    rw [(step3 U _ h (by omega)).1, h0, l _ le_rfl (by omega)]; omega
  have a2 : R + 2 ≤ 14 → owner U (mk R e) (R + 2) = e % 8 * 64 := fun h1 => by
    rw [(step3 U _ (r := R + 1) (by omega) (by omega)).1, a1 (by omega), l _ (by omega) (by omega)]; omega
  refine ⟨a1, a2, fun j => ?_⟩
  induction j with
  | zero => intro h1; rw [Nat.add_zero, (step3 U _ (r := R + 2) (by omega) (by omega)).1, a2 (by omega), l _ (by omega) (by omega)]; omega
  | succ j ih =>
    intro h1
    rw [show R + 3 + (j + 1) = (R + 3 + j) + 1 by omega, (step3 U _ (r := R + 3 + j) (by omega) (by omega)).1, ih (by omega), l _ (by omega) (by omega)]

theorem mk_three {U e : Nat} (he : e < 512) : owner U (mk 3 e) 0 = 0 ∧ owner U (mk 3 e) 1 = e / 128 ∧ owner U (mk 3 e) 2 = e / 8 ∧ owner U (mk 3 e) 3 = e := by
  have h0 := mk_early (U := U) 3 e 0 (by omega) (by omega)
  have l0 : (mk 3 e).leaf 0 = e / 128 % 16 := mk_leaf 3 e 0 (by omega)
  have l1 : (mk 3 e).leaf 1 = e / 8 % 16 := mk_leaf 3 e 1 (by omega)
  have l2 : (mk 3 e).leaf 2 = e % 8 % 8 := mk_leaf 3 e 2 (by omega)
  have s0 := (step4 U (mk 3 e) (r := 0) (by omega)).1
  have s1 := (step4 U (mk 3 e) (r := 1) (by omega)).1
  have s2 := (step3 U (mk 3 e) (r := 2) (by omega) (by omega)).1
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
  rw [h0, l0] at s0; rw [s0, l1] at s1; rw [s1, l2] at s2
  exact ⟨h0, by omega, by omega, by omega⟩

theorem mk_two {U e : Nat} (he : e < 512) (hU : 2 ≤ U) : owner U (mk 2 e) 0 = e / 256 ∧ owner U (mk 2 e) 1 = e / 16 ∧ owner U (mk 2 e) 2 = e := by
  have h0 : owner U (mk 2 e) 0 = e / 256 := by
    show (e / 256) % 64 % U = _
    rw [Nat.mod_eq_of_lt (by omega : e / 256 < 64), Nat.mod_eq_of_lt (by omega)]
  have l0 : (mk 2 e).leaf 0 = e / 16 % 16 := mk_leaf 2 e 0 (by omega)
  have l1 : (mk 2 e).leaf 1 = e % 16 % 16 := mk_leaf 2 e 1 (by omega)
  have s0 := (step4 U (mk 2 e) (r := 0) (by omega)).1
  have s1 := (step4 U (mk 2 e) (r := 1) (by omega)).1
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1
  rw [h0, l0] at s0; rw [s0, l1] at s1
  exact ⟨h0, by omega, by omega⟩

/-- `R = 1`: `e / 16` shifts `u`, `e % 16` the first leaf. -/
theorem mk_one {U e : Nat} (he : e < 1024) (hU : e / 16 < U) : owner U (mk 1 e) 0 = e / 16 ∧ owner U (mk 1 e) 1 = e % 512 ∧
    owner U (mk 1 e) 2 = e % 32 * 16 ∧ owner U (mk 1 e) 3 = e % 4 * 128 ∧ ∀ j, 4 + j ≤ 14 → owner U (mk 1 e) (4 + j) = 0 := by
  have h0 : owner U (mk 1 e) 0 = e / 16 := by
    show (e / 16) % 64 % U = _
    rw [Nat.mod_eq_of_lt (by omega : e / 16 < 64), Nat.mod_eq_of_lt hU]
  have l0 : (mk 1 e).leaf 0 = e % 16 % 16 := mk_leaf 1 e 0 (by omega)
  have l (r : Nat) (h1 : 1 ≤ r) (h2 : r < 15) : (mk 1 e).leaf r = 0 := by
    rw [mk_leaf _ _ _ h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]
  have s0 := (step4 U (mk 1 e) (r := 0) (by omega)).1
  have s1 := (step4 U (mk 1 e) (r := 1) (by omega)).1
  have s2 := (step3 U (mk 1 e) (r := 2) (by omega) (by omega)).1
  have s3 := (step3 U (mk 1 e) (r := 3) (by omega) (by omega)).1
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  rw [h0, l0] at s0; rw [s0, l 1 (by omega) (by omega)] at s1; rw [s1, l 2 (by omega) (by omega)] at s2; rw [s2, l 3 (by omega) (by omega)] at s3
  refine ⟨h0, by omega, by omega, by omega, fun j => ?_⟩
  induction j with
  | zero => intro _; show owner U (mk 1 e) 4 = 0; omega
  | succ j ih =>
    intro h1
    rw [show 4 + (j + 1) = (4 + j) + 1 by omega, (step3 U _ (r := 4 + j) (by omega) (by omega)).1, ih (by omega), l _ (by omega) (by omega)]

variable {j : Nat} {t : Choice}

theorem xor_self_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem agr_xor (L d s a b : Nat) : agr L d (s ^^^ a) (s ^^^ b) ↔ agr L d a b := by
  unfold agr
  rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow]
  exact ⟨fun h => by have := congrArg (fun x => s / 2 ^ (L - d) ^^^ x) h; simpa only [xor_self_cancel] using this, fun h => by rw [h]⟩

theorem meets_act (s t h : Choice) (r d : Nat) : meets r d (act s t) (act s h) ↔ meets r d t h := by
  unfold meets; rw [leaf_act, leaf_act, agr_xor, agr_xor, digit_act, digit_act]

theorem sent_act (s t h : Choice) : leafSent (act s t) (act s h) ↔ leafSent t h := by
  unfold leafSent; rw [leaf_act, leaf_act, agr_xor, digit_act, digit_act]

theorem opened_act (s : Choice) {S : Set Choice} {r o : Nat} (hr : r ≤ 15) (h : opened (2 ^ j) S r o) :
    opened (2 ^ j) (act s '' S) r (owner (2 ^ j) s r ^^^ o) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨act s c, ⟨c, hc, rfl⟩, owner_act s c r hr⟩

theorem child_act (s : Choice) {r : Nat} (hr : r + 1 ≤ 15) (o x : Nat) (hx : x < 2 ^ roundL r) :
    child r (owner (2 ^ j) s r ^^^ o) x = owner (2 ^ j) s (r + 1) ^^^ child r o (s.leaf r ^^^ x) := by
  rw [owner_succ _ _ hr, ← child_xor _ _ _ _ _ (leaf_lt s r) (Nat.xor_lt_two_pow (leaf_lt s r) hx), xor_self_cancel]

theorem knownRev_act (s : Choice) {S : Set Choice} : ∀ k ≤ 14, ∀ o, knownRev (2 ^ j) S k o → knownRev (2 ^ j) (act s '' S) k (owner (2 ^ j) s (14 - k) ^^^ o)
  | 0, _, _, h => opened_act s (by omega) h
  | k + 1, hk, o, h => by
      rw [show 14 - (k + 1) = 13 - k by omega]
      rcases h with h | h
      · exact .inl (opened_act s (by omega) h)
      · refine .inr fun x hx => ?_
        rw [child_act s (by omega) o x hx, show 13 - k + 1 = 14 - k by omega]
        exact knownRev_act s k (by omega) _ (h _ (Nat.xor_lt_two_pow (leaf_lt s _) hx))

theorem known_act (s : Choice) {S : Set Choice} {r o : Nat} (hr : r ≤ 14) (h : known (2 ^ j) S r o) : known (2 ^ j) (act s '' S) r (owner (2 ^ j) s r ^^^ o) := by
  have := knownRev_act s (14 - r) (by omega) o h
  rwa [show 14 - (14 - r) = r by omega] at this

theorem last_act (s : Choice) {S : Set Choice} (h : coveredLast (2 ^ j) S t) : coveredLast (2 ^ j) (act s '' S) (act s t) := fun d hd => by
  obtain ⟨c, hc, h1, h2⟩ := h d hd
  exact ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], by rw [meets_act, sent_act]; exact h2⟩


/-! XOR changes the round-one owner. Fix the original target's book before
moving to the zero path. A visitor can supply a digit only at a matching
owner, so both sides of each comparison use that same book. -/
namespace Fixed
variable {U ow : Nat}

def digit (U ow : Nat) (c : Choice) (r d : Nat) :=
  if h : r < 15 then (digitsAt U ow r (c.wd ⟨r,h⟩).val).getD d 0 else 0

def test (U ow r d : Nat) (t c : Choice) : Prop :=
  agr (roundL r) d (t.leaf r) (c.leaf r) ∧
  (¬agr (roundL r) (d+1) (t.leaf r) (c.leaf r) ∨ digit U ow t r d ≤ digit U ow c r d)

theorem digit_eq {r : Nat} {t c : Choice} (ho : owner U c r = owner U t r) (d : Nat) :
    digit U (owner U t 1) c r d = c.digitAt U r d := by
  unfold digit Choice.digitAt Choice.digitsAt
  by_cases h : r < 15
  · rw [dif_pos h,dif_pos h,ho]
    by_cases e : r = 1
    · subst r; rfl
    · simp [digitsAt,wordsAt,e]
  · rw [dif_neg h,dif_neg h]; rfl

theorem test_iff {t c : Choice} {r : Nat} (ho : owner U c r = owner U t r) (d : Nat) :
    test U (owner U t 1) r d t c ↔ Route.meets U r d t c := by
  unfold test Route.meets
  rw [digit_eq (t := t) (r := r) rfl,digit_eq ho]

theorem test_act (s t c : Choice) (r d : Nat) :
    test U ow r d (act s t) (act s c) ↔ test U ow r d t c := by
  unfold test
  rw [leaf_act,leaf_act,agr_xor,agr_xor]
  rfl

def atRound (U ow : Nat) (S : Set Choice) (K : Nat → Nat → Prop) (t : Choice) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ test U ow r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬agr (roundL r) (d+1) (t.leaf r) x →
      K (r+1) (child r (owner U t r) x)

theorem at_iff {S : Set Choice} {K : Nat → Nat → Prop} {U r : Nat} {t : Choice} :
    atRound U (owner U t 1) S K t r ↔ Route.coveredAt U S K t r := by
  refine forall_congr' fun d => forall_congr' fun _ => or_congr ?_ Iff.rfl
  exact exists_congr fun c => and_congr_right fun _ =>
    ⟨fun h => ⟨h.1,(test_iff h.1 d).mp h.2⟩,fun h => ⟨h.1,(test_iff h.1 d).mpr h.2⟩⟩

def full (U ow : Nat) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, atRound U ow S (known U S) t r) ∧ coveredLast U S t

def direct (U ow : Nat) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, atRound U ow S (opened U S) t r ∧
    (opened U S r (owner U t r) ∨ opened U S (r+1) (owner U t (r+1)))) ∧ coveredLast U S t

theorem at_act (s : Choice) {S : Set Choice} {K K' : Nat → Nat → Prop} {r : Nat} (hr : r < 14) (hK : ∀ o, K (r + 1) o → K' (r + 1) (owner (2 ^ j) s (r + 1) ^^^ o))
    (h : atRound (2 ^ j) ow S K t r) : atRound (2 ^ j) ow (act s '' S) K' (act s t) r := by
  intro d hd
  rcases h d hd with ⟨c, hc, h1, h2⟩ | h
  · exact .inl ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], (test_act s t c r d).mpr h2⟩
  · refine .inr fun x hx a b => ?_
    rw [owner_act _ _ _ (by omega), child_act s (by omega) _ x hx]
    rw [leaf_act, ← xor_self_cancel (s.leaf r) x, agr_xor] at a b
    exact hK _ (h _ (Nat.xor_lt_two_pow (leaf_lt s r) hx) a b)

theorem shift {S : Set Choice} (h : Route.covered (2 ^ j) S t) :
    full (2 ^ j) (owner (2 ^ j) t 1) (act t '' S) (act t t) :=
  ⟨fun r hr => at_act t hr (fun _ => known_act t (by omega))
    (at_iff.mpr (h.1 r hr)),last_act t h.2⟩

theorem unshift {S : Set Choice}
    (h : direct (2 ^ j) (owner (2 ^ j) t 1) S (act t t)) :
    Route.coveredD (2 ^ j) (act t '' S) t := by
  have move : direct (2 ^ j) (owner (2 ^ j) t 1) (act t '' S) (act t (act t t)) :=
    ⟨fun r hr => ⟨at_act t hr (fun _ => opened_act t (by omega)) (h.1 r hr).1, by
      rw [owner_act t (act t t) r (by omega),owner_act t (act t t) (r+1) (by omega)]
      exact (h.1 r hr).2.imp (opened_act t (by omega)) (opened_act t (by omega))⟩,
      last_act t h.2⟩
  rw [act_act] at move
  exact ⟨fun r hr => ⟨at_iff.mp (move.1 r hr).1,(move.1 r hr).2⟩,move.2⟩

end Fixed
end ShrincsGolfCandidate.CodeW.Fire
