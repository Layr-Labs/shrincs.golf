-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Unsent60RootChecks
import ShrincsGolfCandidate.Match.PairTab5

/-! Pair laws and CDF columns for the stopped list prices. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Pair

theorem tab_len : (tab 2).length = 41 ∧ (tab 3).length = 61 ∧ (tab 4).length = 91 := by decide +kernel

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Pair law.** Lists of `(t + 1) / 2` and `t / 2` uniform residues have at most `T` equal pairs with at most
the chance in the table, the exact value rounded up to a multiple of `2 ^ -20`. -/
theorem pair_law {b : ℕ} (hR : Fintype.card R = 2 ^ b) {t : ℕ} (ht : t < (tab b).length) {T : ℕ} (hT : T < thresholds (2 ^ b)) :
    pT R ((t + 1) / 2) (t / 2) (T + 1) ≤ (ent (tab b)[t] T : ℝ) / 2 ^ 20 := by
  rw [pT_congr (S := Fin (2 ^ b)) (by simpa using hR)]
  match b, ht, hT with
  | 0, h, _ | 1, h, _ | _ + 6, h, _ => simp [tab] at h
  | 2, h, hT => exact check_sound tab_ok 1 (by simp) t h T hT
  | 3, h, hT => exact check_sound tab_ok 2 (by simp) t h T hT
  | 4, h, hT => exact check_sound tab_ok 3 (by simp) t h T hT
  | 5, h, hT => exact pair_law5 (by simp) h hT

/-- Longer lists have fewer than `T` pairs less often: the last row of a table covers all later lengths. -/
theorem pT_anti [Nonempty R] {s t : ℕ} (h : s ≤ t) (T : ℕ) :
    pT R ((t + 1) / 2) (t / 2) T ≤ pT R ((s + 1) / 2) (s / 2) T := by
  rw [← pr_cntP (n := (t + 1) / 2) (m := t / 2) le_rfl le_rfl,
    ← pr_cntP (n := (t + 1) / 2) (m := t / 2) (t := s) (by omega) (by omega)]
  exact pr_mono fun p hp => (cntP_mono h _ _).trans_lt hp

end

/-- Bounds for consecutive read lengths starting at s, in units of 2⁻³².
The column index is the actual demand, starting at one. -/
def Column (c T s : ℕ) (xs : List ℕ) : Prop :=
  ∀ i < xs.length, pT (Fin c) ((s+i+1)/2) ((s+i)/2) T ≤ (xs.getD i 0 : ℝ) / 2^32

variable {c T s K n h : ℕ} {xs ys : List ℕ}

theorem Column.nil : Column c T s [] := by simp [Column]

theorem Column.head (hx : Column c T s (n::xs)) :
    pT (Fin c) ((s+1)/2) (s/2) T ≤ (n:ℝ) / 2^32 := by
  simpa using hx 0 (by simp)

theorem Column.tail (hx : Column c T s (n::xs)) : Column c T (s+1) xs := by
  intro i hi
  simpa only [List.getD_cons_succ, Nat.add_right_comm s i 1, ← Nat.add_assoc] using
    hx (i+1) (by simpa)

theorem Column.append (hx : Column c T s xs) (hy : Column c T (s+xs.length) ys) :
    Column c T s (xs ++ ys) := by
  intro i hi
  by_cases a : i < xs.length
  · rw [List.getD_append _ _ _ _ a]
    exact hx i a
  rw [List.length_append] at hi
  rw [List.getD_append_right _ _ _ _ (by omega)]
  have e := hy (i-xs.length) (by omega)
  rwa [show s + xs.length + (i-xs.length) = s+i by omega] at e

/-- Smaller bound where two columns overlap. Keep the longer tail. -/
def tighter : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | x::l, y::r => (bif Nat.ble x y then x else y) :: tighter l r

theorem Column.tighter (hx : Column c T s xs) (hy : Column c T s ys) :
    Column c T s (Pair.tighter xs ys) := by
  induction xs generalizing s ys with
  | nil => exact hy
  | cons x xs ih =>
    cases ys with
    | nil => exact hx
    | cons y ys =>
      intro i hi
      cases i with
      | zero =>
        simp only [Pair.tighter, add_zero, List.getD_cons_zero]
        cases Nat.ble x y
        · exact hy.head
        · exact hx.head
      | succ i =>
        have e := ih hx.tail hy.tail i (by simpa [Pair.tighter] using hi)
        rw [show s+1+i = s+(i+1) by omega] at e
        simpa only [Pair.tighter, List.getD_cons_succ] using e

/-- A checked range can be spliced into the next range using Column.append. -/
theorem Triangle.Upper32.column (hu : Triangle.Upper32 c K n h xs)
    (hlen : xs.length = 2*h) (ht : 0 < T) (hk : T ≤ K) :
    Column c T (2*n+1) (xs.map fun r => Triangle.entry r (T-1)) := by
  intro i hi
  rw [List.length_map] at hi
  have e := hu (2*n+1+i) (by omega) (by omega) (T-1) (by omega)
  rw [Nat.sub_add_cancel ht, show 2*n+1+i-2*n-1 = i by omega] at e
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_map, Option.map_some, Option.getD_some] using e

/-- Reuse the certified 20-bit tables at their actual bucket counts.
All other counts get the empty column and use the analytic fallback. -/
def legacy (c T : ℕ) : List ℕ :=
  let b := Nat.log2 c
  bif Nat.beq (2^b) c && Nat.ble T (thresholds c) then
    (tab b).tail.tail.map fun r => ent r (T-1) * 4096
  else []

theorem legacy_ok (c : ℕ) (ht : 0 < T) : Column c T 2 (legacy c T) := by
  unfold legacy
  dsimp only
  cases he : Nat.beq (2^c.log2) c && Nat.ble T (thresholds c)
  · exact Column.nil
  obtain ⟨hb,hk⟩ := Bool.and_eq_true_iff.mp he
  have hb := Nat.beq_eq.mp hb
  have hk := Nat.le_of_ble_eq_true hk
  simp only [cond_true]
  intro i hi
  rw [List.length_map] at hi
  have hi' : 2+i < (tab c.log2).length := by simp only [List.length_tail] at hi; omega
  have ht' : T-1 < thresholds (2^c.log2) := by rw [hb]; omega
  have e := pair_law (R:=Fin c) (b:=c.log2) (by rw [Fintype.card_fin, hb]) hi' ht'
  rw [Nat.sub_add_cancel ht] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, List.getElem_tail, List.getElem_tail]
  simp only [show i+1+1 = 2+i by omega]
  refine e.trans (le_of_eq ?_)
  push_cast
  ring


namespace Triangle

/-- Store the deficit from one. The first k entries coincide, trailing
entries at one use no space. The checker reads the expanded row itself. -/
def expand (K k p v : ℕ) : ℕ :=
  let rep := fun n => (2^(33*n)-1)/(2^33-1)
  2^32 * rep K - ((2^32-p) * rep k + Nat.shiftLeft v (33*k))

theorem Upper32.append {u : ℕ} (a : Upper32 c K n h xs) (b : Upper32 c K (n+h) u ys)
    (len : xs.length = 2*h) : Upper32 c K n (h+u) (xs ++ ys) := by
  intro t ht hb i hi
  by_cases e : t ≤ 2*(n+h)
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact a t ht e i hi
  rw [List.getD_append_right _ _ _ _ (by omega), len,
    show t-2*n-1-2*h = t-2*(n+h)-1 by omega]
  exact b t (by omega) (by omega) i hi

/-- The first grid point is s=2. A missing threshold contributes no
additional column, leaving the other bounds intact. -/
def extra (K T : ℕ) (rows : List ℕ) :=
  bif Nat.ble T K then rows.tail.map fun r => entry r (T-1) else []

theorem Upper32.extra_ok (hu : Upper32 c K 0 h xs) (len : xs.length = 2*h)
    (ht : 0 < T) : Column c T 2 (extra K T xs) := by
  unfold extra
  cases e : Nat.ble T K
  · exact Column.nil
  have hc := hu.column len ht (Nat.le_of_ble_eq_true e)
  cases xs with
  | nil => exact Column.nil
  | cons x xs =>
    rw [List.map_cons] at hc
    exact hc.tail

end Triangle

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g36x0_ok : Triangle.Upper32 36 295 0 8 g36x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok36x0

theorem g36x8_ok : Triangle.Upper32 36 295 8 8 g36x8 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x8

theorem g36x16_ok : Triangle.Upper32 36 295 16 16 g36x16 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x16

theorem g36x32_ok : Triangle.Upper32 36 295 32 13 g36x32 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x32

theorem g36x45_ok : Triangle.Upper32 36 295 45 13 g36x45 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x45

theorem g36x58_ok : Triangle.Upper32 36 295 58 13 g36x58 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x58

theorem g36x71_ok : Triangle.Upper32 36 295 71 13 g36x71 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x71

theorem g36x84_ok : Triangle.Upper32 36 295 84 13 g36x84 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x84

theorem g36x97_ok : Triangle.Upper32 36 295 97 13 g36x97 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x97

theorem g36x110_ok : Triangle.Upper32 36 295 110 10 g36x110 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok36x110

end GF

open GF in
def gf36 :=
  g36x0 ++ g36x8 ++ g36x16 ++ g36x32 ++ g36x45 ++ g36x58 ++ g36x71 ++ g36x84 ++ g36x97 ++ g36x110

set_option maxRecDepth 8192 in
theorem gf36_len : gf36.length = 240 := by decide +kernel

open GF in
theorem gf36_ok : Triangle.Upper32 36 295 0 120 gf36 := by
  have h110 := g36x110_ok
  have h97 := g36x97_ok.append h110 (by decide +kernel)
  have h84 := g36x84_ok.append h97 (by decide +kernel)
  have h71 := g36x71_ok.append h84 (by decide +kernel)
  have h58 := g36x58_ok.append h71 (by decide +kernel)
  have h45 := g36x45_ok.append h58 (by decide +kernel)
  have h32 := g36x32_ok.append h45 (by decide +kernel)
  have h16 := g36x16_ok.append h32 (by decide +kernel)
  have h8 := g36x8_ok.append h16 (by decide +kernel)
  exact g36x0_ok.append h8 (by decide +kernel)


namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g128x0_ok : Triangle.Upper32 128 290 0 7 g128x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok128x0

theorem g128x7_ok : Triangle.Upper32 128 290 7 19 g128x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x7

theorem g128x26_ok : Triangle.Upper32 128 290 26 24 g128x26 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x26

theorem g128x50_ok : Triangle.Upper32 128 290 50 23 g128x50 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x50

theorem g128x73_ok : Triangle.Upper32 128 290 73 20 g128x73 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x73

theorem g128x93_ok : Triangle.Upper32 128 290 93 20 g128x93 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x93

theorem g128x113_ok : Triangle.Upper32 128 290 113 16 g128x113 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x113

theorem g128x129_ok : Triangle.Upper32 128 290 129 17 g128x129 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x129

theorem g128x146_ok : Triangle.Upper32 128 290 146 23 g128x146 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x146

theorem g128x169_ok : Triangle.Upper32 128 290 169 16 g128x169 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x169

theorem g128x185_ok : Triangle.Upper32 128 290 185 20 g128x185 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x185

theorem g128x205_ok : Triangle.Upper32 128 290 205 17 g128x205 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok128x205

end GF

open GF in
def gf128 :=
  g128x0 ++ g128x7 ++ g128x26 ++ g128x50 ++ g128x73 ++ g128x93 ++ g128x113 ++ g128x129 ++ g128x146 ++ g128x169 ++ g128x185 ++ g128x205

set_option maxRecDepth 8192 in
theorem gf128_len : gf128.length = 444 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf128_ok : Triangle.Upper32 128 290 0 222 gf128 := by
  have h205 := g128x205_ok
  have h185 := g128x185_ok.append h205 (by decide +kernel)
  have h169 := g128x169_ok.append h185 (by decide +kernel)
  have h146 := g128x146_ok.append h169 (by decide +kernel)
  have h129 := g128x129_ok.append h146 (by decide +kernel)
  have h113 := g128x113_ok.append h129 (by decide +kernel)
  have h93 := g128x93_ok.append h113 (by decide +kernel)
  have h73 := g128x73_ok.append h93 (by decide +kernel)
  have h50 := g128x50_ok.append h73 (by decide +kernel)
  have h26 := g128x26_ok.append h50 (by decide +kernel)
  have h7 := g128x7_ok.append h26 (by decide +kernel)
  exact g128x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g256x0_ok : Triangle.Upper32 256 173 0 7 g256x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok256x0

theorem g256x7_ok : Triangle.Upper32 256 173 7 19 g256x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x7

theorem g256x26_ok : Triangle.Upper32 256 173 26 27 g256x26 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x26

theorem g256x53_ok : Triangle.Upper32 256 173 53 27 g256x53 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x53

theorem g256x80_ok : Triangle.Upper32 256 173 80 31 g256x80 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x80

theorem g256x111_ok : Triangle.Upper32 256 173 111 34 g256x111 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x111

theorem g256x145_ok : Triangle.Upper32 256 173 145 30 g256x145 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x145

theorem g256x175_ok : Triangle.Upper32 256 173 175 24 g256x175 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x175

theorem g256x199_ok : Triangle.Upper32 256 173 199 20 g256x199 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x199

theorem g256x219_ok : Triangle.Upper32 256 173 219 23 g256x219 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok256x219

end GF

open GF in
def gf256 :=
  g256x0 ++ g256x7 ++ g256x26 ++ g256x53 ++ g256x80 ++ g256x111 ++ g256x145 ++ g256x175 ++ g256x199 ++ g256x219

set_option maxRecDepth 8192 in
theorem gf256_len : gf256.length = 484 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf256_ok : Triangle.Upper32 256 173 0 242 gf256 := by
  have h219 := g256x219_ok
  have h199 := g256x199_ok.append h219 (by decide +kernel)
  have h175 := g256x175_ok.append h199 (by decide +kernel)
  have h145 := g256x145_ok.append h175 (by decide +kernel)
  have h111 := g256x111_ok.append h145 (by decide +kernel)
  have h80 := g256x80_ok.append h111 (by decide +kernel)
  have h53 := g256x53_ok.append h80 (by decide +kernel)
  have h26 := g256x26_ok.append h53 (by decide +kernel)
  have h7 := g256x7_ok.append h26 (by decide +kernel)
  exact g256x0_ok.append h7 (by decide +kernel)


namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g512x0_ok : Triangle.Upper32 512 72 0 7 g512x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok512x0

theorem g512x7_ok : Triangle.Upper32 512 72 7 19 g512x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x7

theorem g512x26_ok : Triangle.Upper32 512 72 26 26 g512x26 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x26

theorem g512x52_ok : Triangle.Upper32 512 72 52 27 g512x52 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x52

theorem g512x79_ok : Triangle.Upper32 512 72 79 33 g512x79 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x79

theorem g512x112_ok : Triangle.Upper32 512 72 112 33 g512x112 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x112

theorem g512x145_ok : Triangle.Upper32 512 72 145 28 g512x145 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x145

theorem g512x173_ok : Triangle.Upper32 512 72 173 23 g512x173 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x173

theorem g512x196_ok : Triangle.Upper32 512 72 196 13 g512x196 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x196

theorem g512x209_ok : Triangle.Upper32 512 72 209 13 g512x209 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok512x209

end GF

open GF in
def gf512 :=
  g512x0 ++ g512x7 ++ g512x26 ++ g512x52 ++ g512x79 ++ g512x112 ++ g512x145 ++ g512x173 ++ g512x196 ++ g512x209

set_option maxRecDepth 8192 in
theorem gf512_len : gf512.length = 444 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf512_ok : Triangle.Upper32 512 72 0 222 gf512 := by
  have h209 := g512x209_ok
  have h196 := g512x196_ok.append h209 (by decide +kernel)
  have h173 := g512x173_ok.append h196 (by decide +kernel)
  have h145 := g512x145_ok.append h173 (by decide +kernel)
  have h112 := g512x112_ok.append h145 (by decide +kernel)
  have h79 := g512x79_ok.append h112 (by decide +kernel)
  have h52 := g512x52_ok.append h79 (by decide +kernel)
  have h26 := g512x26_ok.append h52 (by decide +kernel)
  have h7 := g512x7_ok.append h26 (by decide +kernel)
  exact g512x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g540x0_ok : Triangle.Upper32 540 70 0 7 g540x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok540x0

theorem g540x7_ok : Triangle.Upper32 540 70 7 19 g540x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x7

theorem g540x26_ok : Triangle.Upper32 540 70 26 26 g540x26 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x26

theorem g540x52_ok : Triangle.Upper32 540 70 52 27 g540x52 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x52

theorem g540x79_ok : Triangle.Upper32 540 70 79 33 g540x79 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x79

theorem g540x112_ok : Triangle.Upper32 540 70 112 33 g540x112 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x112

theorem g540x145_ok : Triangle.Upper32 540 70 145 28 g540x145 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x145

theorem g540x173_ok : Triangle.Upper32 540 70 173 23 g540x173 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x173

theorem g540x196_ok : Triangle.Upper32 540 70 196 13 g540x196 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x196

theorem g540x209_ok : Triangle.Upper32 540 70 209 13 g540x209 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok540x209

end GF

open GF in
def gf540 :=
  g540x0 ++ g540x7 ++ g540x26 ++ g540x52 ++ g540x79 ++ g540x112 ++ g540x145 ++ g540x173 ++ g540x196 ++ g540x209

set_option maxRecDepth 8192 in
theorem gf540_len : gf540.length = 444 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf540_ok : Triangle.Upper32 540 70 0 222 gf540 := by
  have h209 := g540x209_ok
  have h196 := g540x196_ok.append h209 (by decide +kernel)
  have h173 := g540x173_ok.append h196 (by decide +kernel)
  have h145 := g540x145_ok.append h173 (by decide +kernel)
  have h112 := g540x112_ok.append h145 (by decide +kernel)
  have h79 := g540x79_ok.append h112 (by decide +kernel)
  have h52 := g540x52_ok.append h79 (by decide +kernel)
  have h26 := g540x26_ok.append h52 (by decide +kernel)
  have h7 := g540x7_ok.append h26 (by decide +kernel)
  exact g540x0_ok.append h7 (by decide +kernel)


namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g216x0_ok : Triangle.Upper32 216 342 0 7 g216x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok216x0

theorem g216x7_ok : Triangle.Upper32 216 342 7 19 g216x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x7

theorem g216x26_ok : Triangle.Upper32 216 342 26 26 g216x26 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x26

theorem g216x52_ok : Triangle.Upper32 216 342 52 26 g216x52 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x52

theorem g216x78_ok : Triangle.Upper32 216 342 78 12 g216x78 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x78

theorem g216x90_ok : Triangle.Upper32 216 342 90 16 g216x90 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x90

theorem g216x106_ok : Triangle.Upper32 216 342 106 7 g216x106 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x106

theorem g216x113_ok : Triangle.Upper32 216 342 113 16 g216x113 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x113

theorem g216x129_ok : Triangle.Upper32 216 342 129 16 g216x129 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x129

theorem g216x145_ok : Triangle.Upper32 216 342 145 6 g216x145 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x145

theorem g216x151_ok : Triangle.Upper32 216 342 151 16 g216x151 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x151

theorem g216x167_ok : Triangle.Upper32 216 342 167 14 g216x167 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x167

theorem g216x181_ok : Triangle.Upper32 216 342 181 8 g216x181 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x181

theorem g216x189_ok : Triangle.Upper32 216 342 189 16 g216x189 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x189

theorem g216x205_ok : Triangle.Upper32 216 342 205 10 g216x205 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x205

theorem g216x215_ok : Triangle.Upper32 216 342 215 11 g216x215 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x215

theorem g216x226_ok : Triangle.Upper32 216 342 226 16 g216x226 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x226

theorem g216x242_ok : Triangle.Upper32 216 342 242 16 g216x242 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x242

theorem g216x258_ok : Triangle.Upper32 216 342 258 11 g216x258 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x258

theorem g216x269_ok : Triangle.Upper32 216 342 269 16 g216x269 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x269

theorem g216x285_ok : Triangle.Upper32 216 342 285 14 g216x285 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok216x285

end GF

open GF in
def gf216 :=
  g216x0 ++ g216x7 ++ g216x26 ++ g216x52 ++ g216x78 ++ g216x90 ++ g216x106 ++ g216x113 ++ g216x129 ++ g216x145 ++ g216x151 ++ g216x167 ++ g216x181 ++ g216x189 ++ g216x205 ++ g216x215 ++ g216x226 ++ g216x242 ++ g216x258 ++ g216x269 ++ g216x285

set_option maxRecDepth 8192 in
theorem gf216_len : gf216.length = 598 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf216_ok : Triangle.Upper32 216 342 0 299 gf216 := by
  have h285 := g216x285_ok
  have h269 := g216x269_ok.append h285 (by decide +kernel)
  have h258 := g216x258_ok.append h269 (by decide +kernel)
  have h242 := g216x242_ok.append h258 (by decide +kernel)
  have h226 := g216x226_ok.append h242 (by decide +kernel)
  have h215 := g216x215_ok.append h226 (by decide +kernel)
  have h205 := g216x205_ok.append h215 (by decide +kernel)
  have h189 := g216x189_ok.append h205 (by decide +kernel)
  have h181 := g216x181_ok.append h189 (by decide +kernel)
  have h167 := g216x167_ok.append h181 (by decide +kernel)
  have h151 := g216x151_ok.append h167 (by decide +kernel)
  have h145 := g216x145_ok.append h151 (by decide +kernel)
  have h129 := g216x129_ok.append h145 (by decide +kernel)
  have h113 := g216x113_ok.append h129 (by decide +kernel)
  have h106 := g216x106_ok.append h113 (by decide +kernel)
  have h90 := g216x90_ok.append h106 (by decide +kernel)
  have h78 := g216x78_ok.append h90 (by decide +kernel)
  have h52 := g216x52_ok.append h78 (by decide +kernel)
  have h26 := g216x26_ok.append h52 (by decide +kernel)
  have h7 := g216x7_ok.append h26 (by decide +kernel)
  exact g216x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g54x0_ok : Triangle.Upper32 54 334 0 7 g54x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok54x0

theorem g54x7_ok : Triangle.Upper32 54 334 7 20 g54x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x7

theorem g54x27_ok : Triangle.Upper32 54 334 27 26 g54x27 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x27

theorem g54x53_ok : Triangle.Upper32 54 334 53 26 g54x53 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x53

theorem g54x79_ok : Triangle.Upper32 54 334 79 7 g54x79 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x79

theorem g54x86_ok : Triangle.Upper32 54 334 86 20 g54x86 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x86

theorem g54x106_ok : Triangle.Upper32 54 334 106 19 g54x106 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x106

theorem g54x125_ok : Triangle.Upper32 54 334 125 11 g54x125 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x125

theorem g54x136_ok : Triangle.Upper32 54 334 136 14 g54x136 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x136

theorem g54x150_ok : Triangle.Upper32 54 334 150 6 g54x150 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok54x150

end GF

open GF in
def gf54 :=
  g54x0 ++ g54x7 ++ g54x27 ++ g54x53 ++ g54x79 ++ g54x86 ++ g54x106 ++ g54x125 ++ g54x136 ++ g54x150

set_option maxRecDepth 8192 in
theorem gf54_len : gf54.length = 312 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf54_ok : Triangle.Upper32 54 334 0 156 gf54 := by
  have h150 := g54x150_ok
  have h136 := g54x136_ok.append h150 (by decide +kernel)
  have h125 := g54x125_ok.append h136 (by decide +kernel)
  have h106 := g54x106_ok.append h125 (by decide +kernel)
  have h86 := g54x86_ok.append h106 (by decide +kernel)
  have h79 := g54x79_ok.append h86 (by decide +kernel)
  have h53 := g54x53_ok.append h79 (by decide +kernel)
  have h27 := g54x27_ok.append h53 (by decide +kernel)
  have h7 := g54x7_ok.append h27 (by decide +kernel)
  exact g54x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g60x0_ok : Triangle.Upper32 60 310 0 7 g60x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok60x0

theorem g60x7_ok : Triangle.Upper32 60 310 7 16 g60x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x7

theorem g60x23_ok : Triangle.Upper32 60 310 23 27 g60x23 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x23

theorem g60x50_ok : Triangle.Upper32 60 310 50 29 g60x50 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x50

theorem g60x79_ok : Triangle.Upper32 60 310 79 7 g60x79 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x79

theorem g60x86_ok : Triangle.Upper32 60 310 86 21 g60x86 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x86

theorem g60x107_ok : Triangle.Upper32 60 310 107 9 g60x107 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x107

theorem g60x116_ok : Triangle.Upper32 60 310 116 20 g60x116 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x116

theorem g60x136_ok : Triangle.Upper32 60 310 136 11 g60x136 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x136

theorem g60x147_ok : Triangle.Upper32 60 310 147 11 g60x147 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok60x147

end GF

open GF in
def gf60 :=
  g60x0 ++ g60x7 ++ g60x23 ++ g60x50 ++ g60x79 ++ g60x86 ++ g60x107 ++ g60x116 ++ g60x136 ++ g60x147

set_option maxRecDepth 8192 in
theorem gf60_len : gf60.length = 316 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf60_ok : Triangle.Upper32 60 310 0 158 gf60 := by
  have h147 := g60x147_ok
  have h136 := g60x136_ok.append h147 (by decide +kernel)
  have h116 := g60x116_ok.append h136 (by decide +kernel)
  have h107 := g60x107_ok.append h116 (by decide +kernel)
  have h86 := g60x86_ok.append h107 (by decide +kernel)
  have h79 := g60x79_ok.append h86 (by decide +kernel)
  have h50 := g60x50_ok.append h79 (by decide +kernel)
  have h23 := g60x23_ok.append h50 (by decide +kernel)
  have h7 := g60x7_ok.append h23 (by decide +kernel)
  exact g60x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g64x0_ok : Triangle.Upper32 64 336 0 7 g64x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok64x0

theorem g64x7_ok : Triangle.Upper32 64 336 7 20 g64x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x7

theorem g64x27_ok : Triangle.Upper32 64 336 27 26 g64x27 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x27

theorem g64x53_ok : Triangle.Upper32 64 336 53 26 g64x53 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x53

theorem g64x79_ok : Triangle.Upper32 64 336 79 9 g64x79 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x79

theorem g64x88_ok : Triangle.Upper32 64 336 88 20 g64x88 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x88

theorem g64x108_ok : Triangle.Upper32 64 336 108 13 g64x108 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x108

theorem g64x121_ok : Triangle.Upper32 64 336 121 17 g64x121 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x121

theorem g64x138_ok : Triangle.Upper32 64 336 138 16 g64x138 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x138

theorem g64x154_ok : Triangle.Upper32 64 336 154 14 g64x154 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok64x154

end GF

open GF in
def gf64 :=
  g64x0 ++ g64x7 ++ g64x27 ++ g64x53 ++ g64x79 ++ g64x88 ++ g64x108 ++ g64x121 ++ g64x138 ++ g64x154

set_option maxRecDepth 8192 in
theorem gf64_len : gf64.length = 336 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf64_ok : Triangle.Upper32 64 336 0 168 gf64 := by
  have h154 := g64x154_ok
  have h138 := g64x138_ok.append h154 (by decide +kernel)
  have h121 := g64x121_ok.append h138 (by decide +kernel)
  have h108 := g64x108_ok.append h121 (by decide +kernel)
  have h88 := g64x88_ok.append h108 (by decide +kernel)
  have h79 := g64x79_ok.append h88 (by decide +kernel)
  have h53 := g64x53_ok.append h79 (by decide +kernel)
  have h27 := g64x27_ok.append h53 (by decide +kernel)
  have h7 := g64x7_ok.append h27 (by decide +kernel)
  exact g64x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g32x0_ok : Triangle.Upper32 32 360 0 7 g32x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok32x0

theorem g32x7_ok : Triangle.Upper32 32 360 7 17 g32x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x7

theorem g32x24_ok : Triangle.Upper32 32 360 24 22 g32x24 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x24

theorem g32x46_ok : Triangle.Upper32 32 360 46 25 g32x46 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x46

theorem g32x71_ok : Triangle.Upper32 32 360 71 18 g32x71 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x71

theorem g32x89_ok : Triangle.Upper32 32 360 89 18 g32x89 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x89

theorem g32x107_ok : Triangle.Upper32 32 360 107 9 g32x107 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x107

theorem g32x116_ok : Triangle.Upper32 32 360 116 2 g32x116 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x116

theorem g32x118_ok : Triangle.Upper32 32 360 118 8 g32x118 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x118

theorem g32x126_ok : Triangle.Upper32 32 360 126 9 g32x126 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok32x126

end GF

open GF in
def gf32 :=
  g32x0 ++ g32x7 ++ g32x24 ++ g32x46 ++ g32x71 ++ g32x89 ++ g32x107 ++ g32x116 ++ g32x118 ++ g32x126

set_option maxRecDepth 8192 in
theorem gf32_len : gf32.length = 270 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf32_ok : Triangle.Upper32 32 360 0 135 gf32 := by
  have h126 := g32x126_ok
  have h118 := g32x118_ok.append h126 (by decide +kernel)
  have h116 := g32x116_ok.append h118 (by decide +kernel)
  have h107 := g32x107_ok.append h116 (by decide +kernel)
  have h89 := g32x89_ok.append h107 (by decide +kernel)
  have h71 := g32x71_ok.append h89 (by decide +kernel)
  have h46 := g32x46_ok.append h71 (by decide +kernel)
  have h24 := g32x24_ok.append h46 (by decide +kernel)
  have h7 := g32x7_ok.append h24 (by decide +kernel)
  exact g32x0_ok.append h7 (by decide +kernel)

namespace GF
open Cyclic
set_option maxRecDepth 8192

theorem g16x0_ok : Triangle.Upper32 16 228 0 7 g16x0 :=
  Triangle.first_block (by decide) (by decide) (by decide) (by decide) ok16x0

theorem g16x7_ok : Triangle.Upper32 16 228 7 17 g16x7 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok16x7

theorem g16x24_ok : Triangle.Upper32 16 228 24 18 g16x24 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok16x24

theorem g16x42_ok : Triangle.Upper32 16 228 42 22 g16x42 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok16x42

theorem g16x64_ok : Triangle.Upper32 16 228 64 24 g16x64 :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok16x64

end GF

open GF in
def gf16 :=
  g16x0 ++ g16x7 ++ g16x24 ++ g16x42 ++ g16x64

set_option maxRecDepth 8192 in
theorem gf16_len : gf16.length = 176 := by decide +kernel

open GF in
set_option maxRecDepth 8192 in
theorem gf16_ok : Triangle.Upper32 16 228 0 88 gf16 := by
  have h64 := g16x64_ok
  have h42 := g16x42_ok.append h64 (by decide +kernel)
  have h24 := g16x24_ok.append h42 (by decide +kernel)
  have h7 := g16x7_ok.append h24 (by decide +kernel)
  exact g16x0_ok.append h7 (by decide +kernel)

end ShrincsGolfCandidate.Match.Pair
