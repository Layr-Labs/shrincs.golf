-- Modified 2026-12-18 by Kasimir for paired selections and their joint order bits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.PairedView
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
set_option debug.skipKernelTC true

/-! # Firewall: shifting leaf choices by XOR (`CodeWFireAct.lean`, copy of `S2795/FireAct.lean`)

Owners are strings of leaf bits, so they are linear over XOR. `act s c` shifts the owner and leaf bits of `c` by those of `s` and
keeps the words of `c`. `mk R e` shifts the owner of round `R` by `e` and touches no owner before round `R - 2` or after `R + 2`. -/

-- 2026-12-18, Kasimir. Keep leaves, 15 ranks and 6 order bits separate
-- under the paired path shifts. The owner projection follows CodeWBase
-- from Sikloon-btc PR 1008, 95b69c39d6fd.


namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.PairedVerify (midRank edgeRank weight pickMid books)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def count (r : Nat) := if r < 2 then 512 else if r < 14 then 256 else if r = 14 then 255 else 2
instance (r : Nat) : NeZero (count r) := ⟨by unfold count; split_ifs <;> decide⟩
abbrev Tape := (r : Fin 21) → Fin (count r)
abbrev AllLeaves := (r : Fin 15) → Fin (2 ^ roundL r)

def Selection.wd (c : Selection) : Tape := fun r =>
  if h : r.val < 2 then Fin.cast (show 512 = count r by simp [count,h])
    (if r.val = 0 then c.first.2 else c.second.2)
  else if g : r.val < 14 then Fin.cast (show 256 = count r by simp [count,h,g])
    (midRank c r)
  else if z : r.val = 14 then Fin.cast (show 255 = count r by simp [count,z]) c.last.2
  else Fin.cast (show 2 = count r by simp [count,h,g,z]) (c.mid ⟨r.val-15,by omega⟩).1

def fresh (u : Fin 64) (l : AllLeaves) (w : Tape) : Selection where
  u := u
  first := (l 0,w 0)
  second := (l 1,w 1)
  mid j := (Fin.cast (show count (15+j.val) = 2 by simp [count,show ¬ 15+j.val < 2 by omega,
      show ¬ 15+j.val < 14 by omega,show 15+j.val ≠ 14 by omega]) (w ⟨15+j.val,by omega⟩),
    (Fin.cast (show 2 ^ roundL (2+2*j.val) = 8 by unfold roundL; split_ifs <;> omega)
      (l ⟨2+2*j.val,by omega⟩),
     Fin.cast (show count (2+2*j.val) = 256 by unfold count; split_ifs <;> omega)
      (w ⟨2+2*j.val,by omega⟩)),
    (Fin.cast (show 2 ^ roundL (3+2*j.val) = 8 by unfold roundL; split_ifs <;> omega)
      (l ⟨3+2*j.val,by omega⟩),
     Fin.cast (show count (3+2*j.val) = 256 by unfold count; split_ifs <;> omega)
      (w ⟨3+2*j.val,by omega⟩)))
  last := (l 14,w 14)

@[simp] theorem fresh_u (u l w) : (fresh u l w).u = u := rfl
@[simp] theorem fresh_l (u l w) : (fresh u l w).lf = l := by
  funext r
  fin_cases r <;> rfl
@[simp] theorem fresh_w (u l w) : (fresh u l w).wd = w := by
  funext r
  fin_cases r <;> rfl
@[simp] theorem recover (c : Selection) : fresh c.u c.lf c.wd = c := by
  have g : (fresh c.u c.lf c.wd).mid = c.mid := by funext i; fin_cases i <;> rfl
  change Selection.mk c.u c.first c.second (fresh c.u c.lf c.wd).mid c.last = c
  rw [g]

theorem fields {a b : Selection} (hu : a.u = b.u) (hl : a.lf = b.lf) (hw : a.wd = b.wd) : a = b :=
  (recover a).symm.trans ((show fresh a.u a.lf a.wd = fresh b.u b.lf b.wd by rw [hu,hl,hw]).trans (recover b))

@[simp] theorem fresh_eq {u l w u' l' w'} :
    fresh u l w = fresh u' l' w' ↔ u = u' ∧ l = l' ∧ w = w' := by
  constructor
  · intro h
    exact ⟨congrArg Selection.u h,(fresh_l ..).symm.trans ((congrArg Selection.lf h).trans (fresh_l ..)),
      (fresh_w ..).symm.trans ((congrArg Selection.wd h).trans (fresh_w ..))⟩
  rintro ⟨rfl,rfl,rfl⟩; rfl

theorem leaf_def (c : Selection) (r : ℕ) :
    c.leaf r = if h : r < 15 then (c.lf ⟨r,h⟩).val else 0 := rfl

def fixed (U ow : Nat) (c : Selection) (r : Nat) : List Nat :=
  if 2 ≤ r ∧ r < 14 then (books.table (weight c r)).getD (midRank c r).val []
  else (wordsAt U ow r).getD (edgeRank c r) []

theorem fixed_w {a b : Selection} (h : a.wd = b.wd) (U ow r : Nat) :
    fixed U ow a r = fixed U ow b r := by
  have e : ∀ (u : Fin 64) l (w : Tape), fixed U ow (fresh u l w) r =
      fixed U ow (fresh 0 (fun _ => 0) w) r := fun _ _ _ => rfl
  exact (congrArg (fun c => fixed U ow c r) (recover a).symm).trans
    ((e _ _ _).trans (by rw [h,← e b.u b.lf, recover]))

theorem digit_fix (c : Selection) (r d : Nat) :
    c.digit r d = (fixed 0 0 c r).getD d 0 := by
  unfold Selection.digit Selection.digitAt Selection.digitsAt fixed
  simp only [wordsAt, show (0 : Nat) ≠ 16 by decide, if_false]

end ShrincsGolfCandidate.CodeW.Paired

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)

theorem roundL_le (r : Nat) : 2 ≤ roundL r ∧ roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
theorem roundL_lo {r : Nat} (h : r < 2) : roundL r = 4 := by unfold roundL; simp [h]
theorem roundL_mid {r : Nat} (h : 2 ≤ r) (h' : r < 14) : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h']

def fx {n : Nat} (a b : Fin (2 ^ n)) : Fin (2 ^ n) := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.2 b.2⟩
theorem fx_val {n : Nat} (a b : Fin (2 ^ n)) : (fx a b).val = a.val ^^^ b.val := rfl
theorem fx_fx {n : Nat} (a b : Fin (2 ^ n)) : fx a (fx a b) = b := Fin.ext (by simp [fx_val])

/-- Shift owner and leaf bits of `c` by those of `s`. -/
def act (s c : Selection) : Selection where
  u := fx (n := 6) s.u c.u
  first := (fx (n := 4) s.first.1 c.first.1,c.first.2)
  second := (fx (n := 4) s.second.1 c.second.1,c.second.2)
  mid j := ((c.mid j).1,
    (fx (n := 3) (s.mid j).2.1.1 (c.mid j).2.1.1, (c.mid j).2.1.2),
    (fx (n := 3) (s.mid j).2.2.1 (c.mid j).2.2.1, (c.mid j).2.2.2))
  last := (fx (n := 2) s.last.1 c.last.1,c.last.2)

@[simp] theorem act_l (s c : Selection) :
    (act s c).lf = fun r => fx (s.lf r) (c.lf r) := by
  funext r
  fin_cases r <;> rfl
@[simp] theorem act_w (s c : Selection) : (act s c).wd = c.wd := by
  funext r
  fin_cases r <;> rfl

theorem act_act (s c : Selection) : act s (act s c) = c := by
  apply fields (fx_fx (n := 6) s.u c.u)
  · rw [act_l,act_l]; exact funext fun r => fx_fx _ _
  · rw [act_w,act_w]

theorem act_inj (s : Selection) : Function.Injective (act s) := fun a b h => by rw [← act_act s a, h, act_act]

theorem leaf_act (s c : Selection) (r : Nat) : (act s c).leaf r = s.leaf r ^^^ c.leaf r := by
  simp only [leaf_def,act_l,fx_val]; split_ifs <;> simp

theorem digit_act (s c : Selection) (r d : Nat) : (act s c).digit r d = c.digit r d := by
  rw [digit_fix, digit_fix, Paired.fixed_w (act_w s c)]

theorem leaf_lt (c : Selection) (r : Nat) : c.leaf r < 2 ^ roundL r := by
  rw [leaf_def]; split_ifs with h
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

theorem owner_zero (U : Nat) (c : Selection) : View.owner U c 0 = c.u.val % U := rfl
theorem owner_succ (U : Nat) (c : Selection) {r : Nat} (h : r < 15) : View.owner U c (r + 1) = child r (View.owner U c r) (c.leaf r) := by
  exact View.owner_succ U c h

theorem owner_act {j : Nat} (s c : Selection) : ∀ r ≤ 15, View.owner (2 ^ j) (act s c) r = View.owner (2 ^ j) s r ^^^ View.owner (2 ^ j) c r
  | 0, _ => by rw [owner_zero, owner_zero, owner_zero]; exact Nat.xor_mod_two_pow
  | r + 1, h => by
    rw [owner_succ _ _ h, owner_succ _ _ h, owner_succ _ _ h, owner_act s c r (by omega), leaf_act,
      child_xor _ _ _ _ _ (leaf_lt _ _) (leaf_lt _ _)]

theorem owner_lt (U : Nat) (c : Selection) {r : Nat} (h : 0 < r) : View.owner U c r < 512 := by
  cases r with
  | zero => omega
  | succ r => unfold View.owner CodeW.owner; split_ifs
              · exact Nat.mod_lt _ (by decide)
              · decide

/-! ### Shifts of one owner -/

/-- Shift the owner of round `R` by `e`: its own bits are the leaves of the last rounds before `R` (and `u` for `R ≤ 2`). -/
def mk (R e : Nat) : Selection := fresh
  (Fin.ofNat 64 (if R = 1 then e / 16 else if R = 2 then e / 256 else 0))
  (fun r => Fin.ofNat _ (if r.val + 1 = R then e % 2 ^ roundL r else if r.val + 2 = R then e / 2 ^ roundL (r + 1)
    else if r.val + 3 = R then e / 2 ^ (roundL (r + 1) + roundL (r + 2)) else 0))
  (fun _ => 0)

theorem mk_leaf (R e r : Nat) (hr : r < 15) : (mk R e).leaf r = (if r + 1 = R then e % 2 ^ roundL r else if r + 2 = R then e / 2 ^ roundL (r + 1)
    else if r + 3 = R then e / 2 ^ (roundL (r + 1) + roundL (r + 2)) else 0) % 2 ^ roundL r := by
  simp [leaf_def, hr, mk, Fin.ofNat]

theorem owner_next (U : Nat) (c : Selection) {r : Nat} (h : r < 15) (L : Nat) (hL : roundL r = L) :
    View.owner U c (r + 1) = (View.owner U c r * 2 ^ L + c.leaf r) % 512 ∧ c.leaf r < 2 ^ L := by
  subst hL; exact ⟨owner_succ U c h, leaf_lt c r⟩

/-- Owners of `c` in consecutive rounds, for arithmetic. -/
theorem step3 (U : Nat) (c : Selection) {r : Nat} (h : 2 ≤ r) (h' : r < 14) :
    View.owner U c (r + 1) = (View.owner U c r * 8 + c.leaf r) % 512 ∧ c.leaf r < 8 := owner_next U c (by omega) 3 (roundL_mid h h')
theorem step4 (U : Nat) (c : Selection) {r : Nat} (h : r < 2) :
    View.owner U c (r + 1) = (View.owner U c r * 16 + c.leaf r) % 512 ∧ c.leaf r < 16 := owner_next U c (by omega) 4 (roundL_lo h)

/-- The same, digit by digit. -/
theorem dig3 (U : Nat) (c : Selection) {r : Nat} (h : 2 ≤ r) (h' : r < 14) :
    View.owner U c (r + 1) / 8 = View.owner U c r % 64 ∧ View.owner U c (r + 1) % 8 = c.leaf r ∧ c.leaf r < 8 := by
  have := step3 U c h h'; omega
theorem dig4 (U : Nat) (c : Selection) {r : Nat} (h : r < 2) :
    View.owner U c (r + 1) / 16 = View.owner U c r % 32 ∧ View.owner U c (r + 1) % 16 = c.leaf r ∧ c.leaf r < 16 := by
  have := step4 U c h; omega

theorem mk_early {U : Nat} (R e : Nat) : ∀ r, r + 3 ≤ R → R ≤ 14 → View.owner U (mk R e) r = 0
  | 0, h, h' => by
    have : (mk R e).u = 0 := by simp [mk, show R ≠ 1 by omega, show R ≠ 2 by omega]
    rw [owner_zero, this]; exact Nat.zero_mod _
  | r + 1, h, h' => by
    rw [owner_succ _ _ (by omega), mk_early R e r (by omega) h', mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [child]

/-- Effect of `mk R e` on all owners, for `5 ≤ R`. -/
theorem mk_hi {U R e : Nat} (he : e < 512) (h : 4 ≤ R) (h' : R ≤ 14) :
    (∀ r, r + 3 ≤ R → View.owner U (mk R e) r = 0) ∧ View.owner U (mk R e) (R - 2) = e / 64 ∧ View.owner U (mk R e) (R - 1) = e / 8 ∧ View.owner U (mk R e) R = e := by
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
  have e1 : View.owner U (mk (k + 3) e) (k + 1) = e / 64 := by
    rw [owner_succ _ _ (by omega), h0, l0]; unfold child; omega
  have s1 := (step3 U (mk (k + 3) e) (r := k + 1) (by omega) (by omega)).1
  have s2 := (step3 U (mk (k + 3) e) (r := k + 2) (by omega) (by omega)).1
  rw [l1, e1] at s1
  rw [l2, s1] at s2
  refine ⟨fun r hr => mk_early _ _ r hr h', e1, ?_, ?_⟩
  · show View.owner U (mk (k + 3) e) (k + 2) = _; rw [s1]; omega
  · rw [s2]; omega

/-- After round `R` the shift moves out of the owner in three rounds. -/
theorem mk_late {U R e : Nat} (h : 2 ≤ R) (h0 : View.owner U (mk R e) R = e) :
    (R + 1 ≤ 14 → View.owner U (mk R e) (R + 1) = e % 64 * 8) ∧ (R + 2 ≤ 14 → View.owner U (mk R e) (R + 2) = e % 8 * 64) ∧
    ∀ j, R + 3 + j ≤ 14 → View.owner U (mk R e) (R + 3 + j) = 0 := by
  have l (r : Nat) (h1 : R ≤ r) (h2 : r < 15) : (mk R e).leaf r = 0 := by
    rw [mk_leaf _ _ _ h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]
  have a1 : R + 1 ≤ 14 → View.owner U (mk R e) (R + 1) = e % 64 * 8 := fun h1 => by
    rw [(step3 U _ h (by omega)).1, h0, l _ le_rfl (by omega)]; omega
  have a2 : R + 2 ≤ 14 → View.owner U (mk R e) (R + 2) = e % 8 * 64 := fun h1 => by
    rw [(step3 U _ (r := R + 1) (by omega) (by omega)).1, a1 (by omega), l _ (by omega) (by omega)]; omega
  refine ⟨a1, a2, fun j => ?_⟩
  induction j with
  | zero => intro h1; rw [Nat.add_zero, (step3 U _ (r := R + 2) (by omega) (by omega)).1, a2 (by omega), l _ (by omega) (by omega)]; omega
  | succ j ih =>
    intro h1
    rw [show R + 3 + (j + 1) = (R + 3 + j) + 1 by omega, (step3 U _ (r := R + 3 + j) (by omega) (by omega)).1, ih (by omega), l _ (by omega) (by omega)]

theorem mk_three {U e : Nat} (he : e < 512) : View.owner U (mk 3 e) 0 = 0 ∧ View.owner U (mk 3 e) 1 = e / 128 ∧ View.owner U (mk 3 e) 2 = e / 8 ∧ View.owner U (mk 3 e) 3 = e := by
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

theorem mk_two {U e : Nat} (he : e < 512) (hU : 2 ≤ U) : View.owner U (mk 2 e) 0 = e / 256 ∧ View.owner U (mk 2 e) 1 = e / 16 ∧ View.owner U (mk 2 e) 2 = e := by
  have h0 : View.owner U (mk 2 e) 0 = e / 256 := by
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
theorem mk_one {U e : Nat} (he : e < 1024) (hU : e / 16 < U) : View.owner U (mk 1 e) 0 = e / 16 ∧ View.owner U (mk 1 e) 1 = e % 512 ∧
    View.owner U (mk 1 e) 2 = e % 32 * 16 ∧ View.owner U (mk 1 e) 3 = e % 4 * 128 ∧ ∀ j, 4 + j ≤ 14 → View.owner U (mk 1 e) (4 + j) = 0 := by
  have h0 : View.owner U (mk 1 e) 0 = e / 16 := by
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
  | zero => intro _; show View.owner U (mk 1 e) 4 = 0; omega
  | succ j ih =>
    intro h1
    rw [show 4 + (j + 1) = (4 + j) + 1 by omega, (step3 U _ (r := 4 + j) (by omega) (by omega)).1, ih (by omega), l _ (by omega) (by omega)]

variable {j : Nat} {t : Selection}

theorem xor_self_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem agr_xor (L d s a b : Nat) : agr L d (s ^^^ a) (s ^^^ b) ↔ agr L d a b := by
  unfold agr
  rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow]
  exact ⟨fun h => by have := congrArg (fun x => s / 2 ^ (L - d) ^^^ x) h; simpa only [xor_self_cancel] using this, fun h => by rw [h]⟩

theorem meets_act (s t h : Selection) (r d : Nat) : View.meets r d (act s t) (act s h) ↔ View.meets r d t h := by
  unfold View.meets; rw [leaf_act, leaf_act, agr_xor, agr_xor, digit_act, digit_act]

theorem sent_act (s t h : Selection) : View.leafSent (act s t) (act s h) ↔ View.leafSent t h := by
  unfold View.leafSent; rw [leaf_act, leaf_act, agr_xor, digit_act, digit_act]

theorem opened_act (s : Selection) {S : Set Selection} {r o : Nat} (hr : r ≤ 15) (h : View.opened (2 ^ j) S r o) :
    View.opened (2 ^ j) (act s '' S) r (View.owner (2 ^ j) s r ^^^ o) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨act s c, ⟨c, hc, rfl⟩, owner_act s c r hr⟩

theorem child_act (s : Selection) {r : Nat} (hr : r + 1 ≤ 15) (o x : Nat) (hx : x < 2 ^ roundL r) :
    child r (View.owner (2 ^ j) s r ^^^ o) x = View.owner (2 ^ j) s (r + 1) ^^^ child r o (s.leaf r ^^^ x) := by
  rw [owner_succ _ _ hr, ← child_xor _ _ _ _ _ (leaf_lt s r) (Nat.xor_lt_two_pow (leaf_lt s r) hx), xor_self_cancel]

theorem knownRev_act (s : Selection) {S : Set Selection} : ∀ k ≤ 14, ∀ o, View.knownRev (2 ^ j) S k o → View.knownRev (2 ^ j) (act s '' S) k (View.owner (2 ^ j) s (14 - k) ^^^ o)
  | 0, _, _, h => opened_act s (by omega) h
  | k + 1, hk, o, h => by
      rw [show 14 - (k + 1) = 13 - k by omega]
      rcases h with h | h
      · exact .inl (opened_act s (by omega) h)
      · refine .inr fun x hx => ?_
        rw [child_act s (by omega) o x hx, show 13 - k + 1 = 14 - k by omega]
        exact knownRev_act s k (by omega) _ (h _ (Nat.xor_lt_two_pow (leaf_lt s _) hx))

theorem known_act (s : Selection) {S : Set Selection} {r o : Nat} (hr : r ≤ 14) (h : View.known (2 ^ j) S r o) : View.known (2 ^ j) (act s '' S) r (View.owner (2 ^ j) s r ^^^ o) := by
  have := knownRev_act s (14 - r) (by omega) o h
  rwa [show 14 - (14 - r) = r by omega] at this

theorem last_act (s : Selection) {S : Set Selection} (h : View.coveredLast (2 ^ j) S t) : View.coveredLast (2 ^ j) (act s '' S) (act s t) := fun d hd => by
  obtain ⟨c, hc, h1, h2⟩ := h d hd
  exact ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], by rw [meets_act, sent_act]; exact h2⟩


/-! XOR changes the round-one owner. Fix the original target's book before
moving to the zero path. A visitor can supply a digit only at a matching
owner, so both sides of each comparison use that same book. -/
namespace Fixed
variable {U ow : Nat}

def digit (U ow : Nat) (c : Selection) (r d : Nat) :=
  (Paired.fixed U ow c r).getD d 0

def test (U ow r d : Nat) (t c : Selection) : Prop :=
  agr (roundL r) d (t.leaf r) (c.leaf r) ∧
  (¬agr (roundL r) (d+1) (t.leaf r) (c.leaf r) ∨ digit U ow t r d ≤ digit U ow c r d)

theorem digit_eq {r : Nat} {t c : Selection} (ho : View.owner U c r = View.owner U t r) (d : Nat) :
    digit U (View.owner U t 1) c r d = c.digitAt U r d := by
  unfold digit Selection.digitAt Selection.digitsAt Paired.fixed
  by_cases e : r = 1
  · subst r; rw [ho]
  · simp only [wordsAt,if_neg e]

theorem test_iff {t c : Selection} {r : Nat} (ho : View.owner U c r = View.owner U t r) (d : Nat) :
    test U (View.owner U t 1) r d t c ↔ View.Route.meets U r d t c := by
  unfold test View.Route.meets
  rw [digit_eq (t := t) (r := r) rfl,digit_eq ho]

theorem test_act (s t c : Selection) (r d : Nat) :
    test U ow r d (act s t) (act s c) ↔ test U ow r d t c := by
  unfold test
  rw [leaf_act,leaf_act,agr_xor,agr_xor]
  unfold digit; rw [Paired.fixed_w (act_w s t),Paired.fixed_w (act_w s c)]

def atRound (U ow : Nat) (S : Set Selection) (K : Nat → Nat → Prop) (t : Selection) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, View.owner U h r = View.owner U t r ∧ test U ow r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬agr (roundL r) (d+1) (t.leaf r) x →
      K (r+1) (child r (View.owner U t r) x)

theorem at_iff {S : Set Selection} {K : Nat → Nat → Prop} {U r : Nat} {t : Selection} :
    atRound U (View.owner U t 1) S K t r ↔ View.Route.coveredAt U S K t r := by
  refine forall_congr' fun d => forall_congr' fun _ => or_congr ?_ Iff.rfl
  exact exists_congr fun c => and_congr_right fun _ =>
    ⟨fun h => ⟨h.1,(test_iff h.1 d).mp h.2⟩,fun h => ⟨h.1,(test_iff h.1 d).mpr h.2⟩⟩

def full (U ow : Nat) (S : Set Selection) (t : Selection) :=
  (∀ r < 14, atRound U ow S (View.known U S) t r) ∧ View.coveredLast U S t

def direct (U ow : Nat) (S : Set Selection) (t : Selection) :=
  (∀ r < 14, atRound U ow S (View.opened U S) t r ∧
    (View.opened U S r (View.owner U t r) ∨ View.opened U S (r+1) (View.owner U t (r+1)))) ∧ View.coveredLast U S t

theorem at_act (s : Selection) {S : Set Selection} {K K' : Nat → Nat → Prop} {r : Nat} (hr : r < 14) (hK : ∀ o, K (r + 1) o → K' (r + 1) (View.owner (2 ^ j) s (r + 1) ^^^ o))
    (h : atRound (2 ^ j) ow S K t r) : atRound (2 ^ j) ow (act s '' S) K' (act s t) r := by
  intro d hd
  rcases h d hd with ⟨c, hc, h1, h2⟩ | h
  · exact .inl ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], (test_act s t c r d).mpr h2⟩
  · refine .inr fun x hx a b => ?_
    rw [owner_act _ _ _ (by omega), child_act s (by omega) _ x hx]
    rw [leaf_act, ← xor_self_cancel (s.leaf r) x, agr_xor] at a b
    exact hK _ (h _ (Nat.xor_lt_two_pow (leaf_lt s r) hx) a b)

theorem shift {S : Set Selection} (h : View.Route.covered (2 ^ j) S t) :
    full (2 ^ j) (View.owner (2 ^ j) t 1) (act t '' S) (act t t) :=
  ⟨fun r hr => at_act t hr (fun _ => known_act t (by omega))
    (at_iff.mpr (h.1 r hr)),last_act t h.2⟩

theorem unshift {S : Set Selection}
    (h : direct (2 ^ j) (View.owner (2 ^ j) t 1) S (act t t)) :
    View.Route.coveredD (2 ^ j) (act t '' S) t := by
  have move : direct (2 ^ j) (View.owner (2 ^ j) t 1) (act t '' S) (act t (act t t)) :=
    ⟨fun r hr => ⟨at_act t hr (fun _ => opened_act t (by omega)) (h.1 r hr).1, by
      rw [owner_act t (act t t) r (by omega),owner_act t (act t t) (r+1) (by omega)]
      exact (h.1 r hr).2.imp (opened_act t (by omega)) (opened_act t (by omega))⟩,
      last_act t h.2⟩
  rw [act_act] at move
  exact ⟨fun r hr => ⟨at_iff.mp (move.1 r hr).1,(move.1 r hr).2⟩,move.2⟩

end Fixed
end ShrincsGolfCandidate.CodeW.Fire
