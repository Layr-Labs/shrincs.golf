import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Requests
import ShrincsGolfCandidate.F139_2846.OccOwner
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The 54n-C3 codebooks and X51 message-digest decoder. -/

namespace ShrincsGolfCandidate.F139_2846.BgsCode

open ShrincsGolfCandidate.F139_2846.OccOwner
open scoped BigOperators

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev BGS_ROUNDS : Nat := 12
abbrev BGS_U_BITS : Nat := 5
abbrev BGS_U : Nat := 32
abbrev BGS_POS_BITS : Nat := 37
abbrev BGS_POS : Nat := 2 ^ 37
abbrev BGS_MAX_CTR : Nat := 2 ^ 25 - 1

abbrev BGS_GATE_SHIFT : Nat := 37
abbrev BGS_GATE_LIM : Nat := 1214
abbrev BGS_T_MSG : Nat := 110558

abbrev BGS_N0 : Nat := 470
abbrev BGS_NGL : Nat := 240
abbrev BGS_NG : Nat := 2353
abbrev BGS_NL : Nat := 689

abbrev BGS_M2 : Nat := BGS_N0 * BGS_NGL ^ 4 * BGS_NL
abbrev BGS_K2 : Nat := 17169
abbrev BGS_LIM2 : Nat := BGS_K2 * BGS_M2

abbrev BGS_M3 : Nat := BGS_NGL ^ 5 * BGS_NG
abbrev BGS_K3 : Nat := 9845
abbrev BGS_LIM3 : Nat := BGS_K3 * BGS_M3

theorem bgs_lim2_eq : BGS_LIM2 = 18446205700915200000 := by decide
theorem bgs_lim3_eq : BGS_LIM3 = 18445645430784000000 := by decide
theorem bgs_lim2_lt : BGS_LIM2 < 2 ^ 64 := by decide
theorem bgs_lim3_lt : BGS_LIM3 < 2 ^ 64 := by decide
theorem bgs_m2_pos : 0 < BGS_M2 := by decide
theorem bgs_m3_pos : 0 < BGS_M3 := by decide

/-- Constant fiber size of `decodeHMsg` over accepted 256-bit oracle outputs. -/
abbrev HMSG_FIBER_SIZE : Nat := BGS_GATE_LIM * 2 ^ 12 * BGS_K2 * BGS_K3

/-- Exact number of decoded BGS tuples. -/
abbrev HMSG_SPACE_SIZE : Nat := BGS_POS * BGS_U * 16 ^ 11 * 8 * BGS_M2 * BGS_M3

/-- Exact count of accepted 256-bit `H_MSG` oracle answers. -/
abbrev HMSG_ACCEPT_COUNT : Nat := (BGS_GATE_LIM * 2 ^ 37) * 2 ^ 64 * BGS_LIM2 * BGS_LIM3

theorem hmsg_accept_eq_mul : HMSG_ACCEPT_COUNT = HMSG_FIBER_SIZE * HMSG_SPACE_SIZE := by decide

/-! ### Four BGS-CC Shapes (`shape0`, `shapeGL`, `shapeG`, `shapeL`) -/

def r0Caps : Fin 4 → Nat
  | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 9

def shape0 : GuardlessShape := ⟨4, r0Caps, 14⟩

def suffixWays0 : Nat → Nat → Nat
  | 0, t => ([1, 4, 10, 20, 35, 56, 84, 120, 164, 215, 270, 326, 380, 429, 470] : List Nat).getD t 0
  | 1, t => ([1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 61, 66, 69, 70, 69] : List Nat).getD t 0
  | 2, t => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 8, 7, 6, 5] : List Nat).getD t 0
  | 3, t => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | 4, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | _, _ => 0

def capList0 : Nat → Nat | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 9 | _ => 0

def rglCaps : Fin 4 → Nat
  | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 4

def shapeGL : GuardlessShape := ⟨4, rglCaps, 11⟩

def suffixWaysGL : Nat → Nat → Nat
  | 0, t => ([1, 4, 10, 20, 35, 55, 80, 110, 144, 179, 212, 240] : List Nat).getD t 0
  | 1, t => ([1, 3, 6, 10, 15, 20, 25, 30, 35, 38, 39, 38] : List Nat).getD t 0
  | 2, t => ([1, 2, 3, 4, 5, 5, 5, 5, 5, 4, 3, 2] : List Nat).getD t 0
  | 3, t => ([1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | 4, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | _, _ => 0

def capListGL : Nat → Nat | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 4 | _ => 0

def rgCaps : Fin 5 → Nat
  | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 10

def shapeG : GuardShape := ⟨4, rgCaps, 14⟩

def suffixWaysG : Nat → Nat → Nat
  | 0, t => ([1, 5, 15, 35, 70, 126, 210, 330, 493, 703, 961, 1264, 1605, 1973, 2353] : List Nat).getD t 0
  | 1, t => ([1, 4, 10, 20, 35, 56, 84, 120, 164, 214, 268, 323, 376, 424, 464] : List Nat).getD t 0
  | 2, t => ([1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 61, 63, 63, 61] : List Nat).getD t 0
  | 3, t => ([1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 7, 6, 5, 4] : List Nat).getD t 0
  | 4, t => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] : List Nat).getD t 0
  | 5, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | _, _ => 0

def capListG : Nat → Nat | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 7 | 4 => 10 | _ => 0

def rlCaps : Fin 4 → Nat
  | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 10 | ⟨3, _⟩ => 12

def shapeL : GuardShape := ⟨3, rlCaps, 16⟩

def suffixWaysL : Nat → Nat → Nat
  | 0, t => ([1, 4, 10, 20, 35, 56, 84, 120, 165, 219, 281, 349, 421, 494, 565, 631, 689] : List Nat).getD t 0
  | 1, t => ([1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 88, 92, 94, 94] : List Nat).getD t 0
  | 2, t => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11, 10, 9, 8, 7] : List Nat).getD t 0
  | 3, t => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] : List Nat).getD t 0
  | 4, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | _, _ => 0

def capListL : Nat → Nat | 0 => 8 | 1 => 9 | 2 => 10 | 3 => 12 | _ => 0

def rowCap (ri d : Nat) : Nat :=
  if ri = 0 then capList0 d
  else if ri = 5 then capListG d
  else if ri = 11 then capListL d
  else capListGL d

def unrankWith (ways : Nat → Nat → Nat) (cap : Nat → Nat) (k sum rank : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let res := RankedWords.pick (ways (k + 1)) (cap k) sum rank
    res.1 :: unrankWith ways cap (k + 1) (sum - res.1) res.2 n

def r0Digits (rank : Nat) : List Nat := unrankWith suffixWays0 capList0 0 14 rank 4
def rglDigits (rank : Nat) : List Nat := unrankWith suffixWaysGL capListGL 0 11 rank 4
def rgDigits (rank : Nat) : List Nat := unrankWith suffixWaysG capListG 0 14 rank 5
def rlDigits (rank : Nat) : List Nat := unrankWith suffixWaysL capListL 0 16 rank 4

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 30000 in
theorem r0_enum_eq :
    (RankedWords.enumerate r0Caps 14).map List.ofFn = (List.range BGS_N0).map r0Digits := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 30000 in
theorem rgl_enum_eq :
    (RankedWords.enumerate rglCaps 11).map List.ofFn = (List.range BGS_NGL).map rglDigits := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 80000 in
theorem rg_enum_eq :
    (RankedWords.enumerate rgCaps 14).map List.ofFn = (List.range BGS_NG).map rgDigits := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 30000 in
theorem rl_enum_eq :
    (RankedWords.enumerate rlCaps 16).map List.ofFn = (List.range BGS_NL).map rlDigits := by
  decide +kernel

theorem r0Count : (RankedWords.enumerate r0Caps 14).length = BGS_N0 := by
  have h := congrArg List.length r0_enum_eq
  simpa only [List.length_map, List.length_range] using h

theorem rglCount : (RankedWords.enumerate rglCaps 11).length = BGS_NGL := by
  have h := congrArg List.length rgl_enum_eq
  simpa only [List.length_map, List.length_range] using h

theorem rgCount : (RankedWords.enumerate rgCaps 14).length = BGS_NG := by
  have h := congrArg List.length rg_enum_eq
  simpa only [List.length_map, List.length_range] using h

theorem rlCount : (RankedWords.enumerate rlCaps 16).length = BGS_NL := by
  have h := congrArg List.length rl_enum_eq
  simpa only [List.length_map, List.length_range] using h

noncomputable def r0WordEquiv : Fin BGS_N0 ≃ RankedWords.Word r0Caps 14 :=
  RankedWords.rank r0Caps 14 r0Count

noncomputable def rglWordEquiv : Fin BGS_NGL ≃ RankedWords.Word rglCaps 11 :=
  RankedWords.rank rglCaps 11 rglCount

noncomputable def rgWordEquiv : Fin BGS_NG ≃ RankedWords.Word rgCaps 14 :=
  RankedWords.rank rgCaps 14 rgCount

noncomputable def rlWordEquiv : Fin BGS_NL ≃ RankedWords.Word rlCaps 16 :=
  RankedWords.rank rlCaps 16 rlCount

theorem r0Digits_eq_ofFn (r : Fin BGS_N0) : r0Digits r.val = List.ofFn (r0WordEquiv r).val := by
  have l : r.val < (List.range BGS_N0).length := by simp [r.isLt]
  have k : r.val < (RankedWords.enumerate r0Caps 14).length := by rw [r0Count]; exact r.isLt
  have h := congrArg (fun xs : List (List Nat) => xs[r.val]?) r0_enum_eq.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_eq_getElem k,
    List.getElem_range, Option.map_some, Option.some.injEq] at h
  exact h

theorem rglDigits_eq_ofFn (r : Fin BGS_NGL) : rglDigits r.val = List.ofFn (rglWordEquiv r).val := by
  have l : r.val < (List.range BGS_NGL).length := by simp [r.isLt]
  have k : r.val < (RankedWords.enumerate rglCaps 11).length := by rw [rglCount]; exact r.isLt
  have h := congrArg (fun xs : List (List Nat) => xs[r.val]?) rgl_enum_eq.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_eq_getElem k,
    List.getElem_range, Option.map_some, Option.some.injEq] at h
  exact h

theorem rgDigits_eq_ofFn (r : Fin BGS_NG) : rgDigits r.val = List.ofFn (rgWordEquiv r).val := by
  have l : r.val < (List.range BGS_NG).length := by simp [r.isLt]
  have k : r.val < (RankedWords.enumerate rgCaps 14).length := by rw [rgCount]; exact r.isLt
  have h := congrArg (fun xs : List (List Nat) => xs[r.val]?) rg_enum_eq.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_eq_getElem k,
    List.getElem_range, Option.map_some, Option.some.injEq] at h
  exact h

theorem rlDigits_eq_ofFn (r : Fin BGS_NL) : rlDigits r.val = List.ofFn (rlWordEquiv r).val := by
  have l : r.val < (List.range BGS_NL).length := by simp [r.isLt]
  have k : r.val < (RankedWords.enumerate rlCaps 16).length := by rw [rlCount]; exact r.isLt
  have h := congrArg (fun xs : List (List Nat) => xs[r.val]?) rl_enum_eq.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_eq_getElem k,
    List.getElem_range, Option.map_some, Option.some.injEq] at h
  exact h

def r0Digit (r : Fin BGS_N0) (j : Fin 4) : Nat := (r0Digits r.val).getD j.val 0
def rglDigit (r : Fin BGS_NGL) (j : Fin 4) : Nat := (rglDigits r.val).getD j.val 0
def rgDigit (r : Fin BGS_NG) (j : Fin 5) : Nat := (rgDigits r.val).getD j.val 0
def rlDigit (r : Fin BGS_NL) (j : Fin 4) : Nat := (rlDigits r.val).getD j.val 0

theorem r0Digit_eq (r : Fin BGS_N0) (j : Fin 4) : r0Digit r j = (r0WordEquiv r).val j := by
  simp only [r0Digit, r0Digits_eq_ofFn, List.getD_eq_getElem?_getD]; fin_cases j <;> rfl

theorem rglDigit_eq (r : Fin BGS_NGL) (j : Fin 4) : rglDigit r j = (rglWordEquiv r).val j := by
  simp only [rglDigit, rglDigits_eq_ofFn, List.getD_eq_getElem?_getD]; fin_cases j <;> rfl

theorem rgDigit_eq (r : Fin BGS_NG) (j : Fin 5) : rgDigit r j = (rgWordEquiv r).val j := by
  simp only [rgDigit, rgDigits_eq_ofFn, List.getD_eq_getElem?_getD]; fin_cases j <;> rfl

theorem rlDigit_eq (r : Fin BGS_NL) (j : Fin 4) : rlDigit r j = (rlWordEquiv r).val j := by
  simp only [rlDigit, rlDigits_eq_ofFn, List.getD_eq_getElem?_getD]; fin_cases j <;> rfl

theorem r0Digit_le (r : Fin BGS_N0) (j : Fin 4) : r0Digit r j ≤ r0Caps j := by
  rw [r0Digit_eq]; exact (r0WordEquiv r).property.1 j

theorem rglDigit_le (r : Fin BGS_NGL) (j : Fin 4) : rglDigit r j ≤ rglCaps j := by
  rw [rglDigit_eq]; exact (rglWordEquiv r).property.1 j

theorem rgDigit_le (r : Fin BGS_NG) (j : Fin 5) : rgDigit r j ≤ rgCaps j := by
  rw [rgDigit_eq]; exact (rgWordEquiv r).property.1 j

theorem rlDigit_le (r : Fin BGS_NL) (j : Fin 4) : rlDigit r j ≤ rlCaps j := by
  rw [rlDigit_eq]; exact (rlWordEquiv r).property.1 j

theorem r0Digit_sum (r : Fin BGS_N0) : (∑ j : Fin 4, r0Digit r j) = 14 := by
  simp_rw [r0Digit_eq]; exact (r0WordEquiv r).property.2

theorem rglDigit_sum (r : Fin BGS_NGL) : (∑ j : Fin 4, rglDigit r j) = 11 := by
  simp_rw [rglDigit_eq]; exact (rglWordEquiv r).property.2

theorem rgDigit_sum (r : Fin BGS_NG) : (∑ j : Fin 5, rgDigit r j) = 14 := by
  simp_rw [rgDigit_eq]; exact (rgWordEquiv r).property.2

theorem rlDigit_sum (r : Fin BGS_NL) : (∑ j : Fin 4, rlDigit r j) = 16 := by
  simp_rw [rlDigit_eq]; exact (rlWordEquiv r).property.2

/-! ### Decoded `H_MSG` Structure and Exact Uniformity -/

structure HMsgDecoded where
  pos : Fin BGS_POS
  uInit : Fin BGS_U
  edges11 : Fin 11 → Fin 16
  edge11 : Fin 8
  rk0 : Fin BGS_N0
  rkGL : Fin 9 → Fin BGS_NGL
  rkG5 : Fin BGS_NG
  rkL : Fin BGS_NL
  deriving DecidableEq

/-- Canonical equivalence with flat product for `Fintype` and `card`. -/
def hmsgDecodedEquiv :
    HMsgDecoded ≃
      ((Fin BGS_POS × Fin BGS_U) × ((Fin 11 → Fin 16) × Fin 8)) ×
      ((Fin BGS_N0 × (Fin 6 → Fin BGS_NGL)) × (((Fin 3 → Fin BGS_NGL) × Fin BGS_NG) × Fin BGS_NL)) where
  toFun d :=
    (((d.pos, d.uInit), (d.edges11, d.edge11)),
     ((d.rk0, fun i => d.rkGL ⟨i.val, by omega⟩),
      ((fun i => d.rkGL ⟨6 + i.val, by omega⟩, d.rkG5), d.rkL)))
  invFun p :=
    { pos := p.1.1.1
      uInit := p.1.1.2
      edges11 := p.1.2.1
      edge11 := p.1.2.2
      rk0 := p.2.1.1
      rkGL := fun i =>
        if h : i.val < 6 then p.2.1.2 ⟨i.val, h⟩
        else p.2.2.1.1 ⟨i.val - 6, by omega⟩
      rkG5 := p.2.2.1.2
      rkL := p.2.2.2 }
  left_inv d := by
    cases d with
    | mk pos u e11 eL r0 rGL rG rL =>
      simp only [HMsgDecoded.mk.injEq, true_and, and_true]
      funext i
      by_cases h : i.val < 6
      · simp [h]
      · simp only [h, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨⟨pos, u⟩, ⟨e11, eL⟩⟩, ⟨⟨r0, rGL1⟩, ⟨⟨rGL2, rG⟩, rL⟩⟩⟩
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext ?_ rfl) rfl))
    · funext i; simp [i.isLt]
    · funext i
      have h : ¬ (6 + i.val < 6) := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

instance : Fintype HMsgDecoded := Fintype.ofEquiv _ hmsgDecodedEquiv.symm

theorem card_HMsgDecoded : Fintype.card HMsgDecoded = HMSG_SPACE_SIZE := by
  rw [Fintype.card_congr hmsgDecodedEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  decide

/-! ### De Bruijn Owner Progression (`ri = 0..11`) -/

def initOwner (u : Fin BGS_U) : Owner :=
  Owner.initial ⟨u.val / 16, by have h := u.isLt; unfold BGS_U at h; omega⟩ ⟨u.val % 16, Nat.mod_lt _ (by decide)⟩

theorem initOwner_addr (u : Fin BGS_U) : (initOwner u).addr = u.val := by
  simp only [initOwner, Owner.initial_addr]
  have := Nat.div_add_mod u.val 16
  omega

def bgsOwnerAux (u : Owner) (edges11 : Fin 11 → Fin 16) : Nat → Owner
  | 0 => u
  | k + 1 =>
    if h : k < 11 then (bgsOwnerAux u edges11 k).shift (edges11 ⟨k, h⟩)
    else bgsOwnerAux u edges11 k

def bgsOwner (d : HMsgDecoded) (ri : Fin BGS_ROUNDS) : Owner :=
  bgsOwnerAux (initOwner d.uInit) d.edges11 ri.val

theorem bgsOwner_zero (d : HMsgDecoded) : bgsOwner d ⟨0, by decide⟩ = initOwner d.uInit := rfl

theorem bgsOwner_succ (d : HMsgDecoded) (k : Fin 11) :
    bgsOwner d ⟨k.val + 1, by unfold BGS_ROUNDS; omega⟩ =
      (bgsOwner d ⟨k.val, by unfold BGS_ROUNDS; omega⟩).shift (d.edges11 k) := by
  simp [bgsOwner, bgsOwnerAux, k.isLt]

/-- Guardless rank index `0..8` for `ri ∈ {1..4, 6..10}`: `ri - 1` if `ri < 5` else `ri - 2`. -/
def glRankIdx (ri : Nat) : Nat := if ri < 5 then ri - 1 else ri - 2

/-! ### Exact 4-Word `H_MSG` Acceptance and Mixed-Radix Unpacking -/

def hmsgValidWords (w0 w2 w3 : BitVec 64) : Bool :=
  decide (w0.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG) &&
    decide (w2.toNat < BGS_LIM2) && decide (w3.toNat < BGS_LIM3)

def hmsgValid (x : BitVec 256) : Bool :=
  hmsgValidWords (x.extractLsb' 0 64) (x.extractLsb' 128 64) (x.extractLsb' 192 64)

def hmsgPayload (x : BitVec 256) : Nat :=
  (x.extractLsb' 0 64).toNat / 2 ^ 37 % BGS_T_MSG

def hmsgTarget (t0 t1 : Fin BGS_T_MSG) (pos : Nat) : Nat :=
  if pos / 2 ^ 36 % 2 = 0 then t0.val else t1.val

theorem hmsgTarget_lt (t0 t1 : Fin BGS_T_MSG) (pos : Nat) : hmsgTarget t0 t1 pos < BGS_T_MSG := by
  unfold hmsgTarget
  split <;> exact Fin.isLt _

def hmsgAcceptWordsFor (t0 t1 : Fin BGS_T_MSG) (w0 w2 w3 : BitVec 64) : Bool :=
  hmsgValidWords w0 w2 w3 &&
    decide (w0.toNat / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 w0.toNat)

def hmsgAcceptFor (t0 t1 : Fin BGS_T_MSG) (x : BitVec 256) : Bool :=
  hmsgAcceptWordsFor t0 t1 (x.extractLsb' 0 64) (x.extractLsb' 128 64) (x.extractLsb' 192 64)

def unpackW2 (x : Nat) : (Fin BGS_N0 × (Fin 4 → Fin BGS_NGL)) × Fin BGS_NL :=
  ((⟨x % BGS_N0, Nat.mod_lt _ (by decide)⟩,
    fun i => ⟨(x / BGS_N0 / BGS_NGL ^ i.val) % BGS_NGL, Nat.mod_lt _ (by decide)⟩),
   ⟨x / (BGS_N0 * BGS_NGL ^ 4) % BGS_NL, Nat.mod_lt _ (by decide)⟩)

def packW2 (r0 : Fin BGS_N0) (rGL : Fin 4 → Fin BGS_NGL) (rL : Fin BGS_NL) : Nat :=
  r0.val + BGS_N0 * ((∑ i : Fin 4, (rGL i).val * BGS_NGL ^ i.val) + BGS_NGL ^ 4 * rL.val)

def unpackW3 (x : Nat) : (Fin 5 → Fin BGS_NGL) × Fin BGS_NG :=
  (fun i => ⟨(x / BGS_NGL ^ i.val) % BGS_NGL, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / BGS_NGL ^ 5) % BGS_NG, Nat.mod_lt _ (by decide)⟩)

def packW3 (rGL : Fin 5 → Fin BGS_NGL) (rG : Fin BGS_NG) : Nat :=
  (∑ i : Fin 5, (rGL i).val * BGS_NGL ^ i.val) + BGS_NGL ^ 5 * rG.val

private theorem sum_base_lt (B k : Nat) (f : Fin k → Fin B) :
    (∑ i : Fin k, (f i).val * B ^ i.val) < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlo : (∑ i : Fin k, (f i.castSucc).val * B ^ i.val) < B ^ k := ih (fun i => f i.castSucc)
    have hhi : (f (Fin.last k)).val + 1 ≤ B := (f (Fin.last k)).isLt
    have hmul : ((f (Fin.last k)).val + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hhi
    rw [Nat.add_mul, one_mul] at hmul
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ, mul_comm (B ^ k) B]
    omega

private theorem sum_base_digit (B k : Nat) (hB : 0 < B) (f : Fin k → Fin B) (j : Fin k) :
    ((∑ i : Fin k, (f i).val * B ^ i.val) / B ^ j.val) % B = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * B ^ (i.val + 1)) =
        B * ∑ i : Fin k, (f i.succ).val * B ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j'
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih (fun i => f i.succ) j'

private theorem pack_base_unpack (B k : Nat) (_hB : 0 < B) (x : Nat) (hx : x < B ^ k) :
    (∑ i : Fin k, ((x / B ^ i.val) % B) * B ^ i.val) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp; omega
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / B < B ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / B ^ (i.val + 1)) % B) * B ^ (i.val + 1)) =
        B * ∑ i : Fin k, (((x / B) / B ^ i.val) % B) * B ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / B) hdiv, add_comm, Nat.div_add_mod]

theorem packW2_lt (r0 : Fin BGS_N0) (rGL : Fin 4 → Fin BGS_NGL) (rL : Fin BGS_NL) :
    packW2 r0 rGL rL < BGS_M2 := by
  have h0 := r0.isLt
  have hL := rL.isLt
  have hGL := sum_base_lt BGS_NGL 4 rGL
  unfold packW2 BGS_M2
  simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
  omega

theorem unpackW2_packW2 (r0 : Fin BGS_N0) (rGL : Fin 4 → Fin BGS_NGL) (rL : Fin BGS_NL) :
    unpackW2 (packW2 r0 rGL rL) = ((r0, rGL), rL) := by
  have h0 := r0.isLt
  have hL := rL.isLt
  have hGL := sum_base_lt BGS_NGL 4 rGL
  refine Prod.ext (Prod.ext (Fin.ext ?_) ?_) (Fin.ext ?_)
  · simp only [unpackW2, packW2]
    simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
    omega
  · funext i
    have hDigit := sum_base_digit BGS_NGL 4 (by decide) rGL i
    apply Fin.ext
    simp only [unpackW2, packW2]
    fin_cases i <;> simp only [Fin.val_zero, Fin.val_one] at hDigit ⊢ <;> (simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *; omega)
  · simp only [unpackW2, packW2]
    simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
    omega

private theorem sum_unpack_mod (k x : Nat) :
    (∑ i : Fin k, ((x / BGS_NGL ^ i.val) % BGS_NGL) * BGS_NGL ^ i.val) = x % BGS_NGL ^ k := by
  have hmod := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < BGS_NGL) (n := k))
  rw [← pack_base_unpack BGS_NGL k (by decide) (x % BGS_NGL ^ k) hmod]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hpow : BGS_NGL ^ k = BGS_NGL ^ i.val * (BGS_NGL * BGS_NGL ^ (k - i.val - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - i.val),
      ← pow_add, Nat.add_sub_cancel' (by omega)]
  conv_lhs => rw [← Nat.div_add_mod x (BGS_NGL ^ k), add_comm, hpow, mul_assoc, mul_assoc]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left, ← hpow]

theorem packW2_unpackW2 (x : Nat) (hx : x < BGS_M2) :
    packW2 (unpackW2 x).1.1 (unpackW2 x).1.2 (unpackW2 x).2 = x := by
  simp only [packW2, unpackW2]
  rw [sum_unpack_mod]
  unfold BGS_M2 at hx
  simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
  omega

theorem packW3_lt (rGL : Fin 5 → Fin BGS_NGL) (rG : Fin BGS_NG) :
    packW3 rGL rG < BGS_M3 := by
  have hG := rG.isLt
  have hGL := sum_base_lt BGS_NGL 5 rGL
  unfold packW3 BGS_M3
  simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
  omega

theorem unpackW3_packW3 (rGL : Fin 5 → Fin BGS_NGL) (rG : Fin BGS_NG) :
    unpackW3 (packW3 rGL rG) = (rGL, rG) := by
  have hG := rG.isLt
  have hGL := sum_base_lt BGS_NGL 5 rGL
  refine Prod.ext ?_ (Fin.ext ?_)
  · funext i
    have hDigit := sum_base_digit BGS_NGL 5 (by decide) rGL i
    apply Fin.ext
    simp only [unpackW3, packW3]
    fin_cases i <;> simp only [Fin.val_zero, Fin.val_one] at hDigit ⊢ <;> (simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *; omega)
  · simp only [unpackW3, packW3]
    simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
    omega

theorem packW3_unpackW3 (x : Nat) (hx : x < BGS_M3) :
    packW3 (unpackW3 x).1 (unpackW3 x).2 = x := by
  simp only [packW3, unpackW3]
  rw [sum_unpack_mod]
  unfold BGS_M3 at hx
  simp only [BGS_N0, BGS_NGL, BGS_NG, BGS_NL] at *
  omega

def decodeHMsgWords (w0 w1 w2 w3 : BitVec 64) : HMsgDecoded :=
  let u2 := unpackW2 (w2.toNat % BGS_M2)
  let u3 := unpackW3 (w3.toNat % BGS_M3)
  { pos := ⟨w0.toNat % BGS_POS, Nat.mod_lt _ (by decide)⟩
    uInit := ⟨(w1.toNat / 2 ^ 47) % BGS_U, Nat.mod_lt _ (by decide)⟩
    edges11 := fun i => ⟨(w1.toNat / 2 ^ (4 * i.val)) % 16, Nat.mod_lt _ (by decide)⟩
    edge11 := ⟨(w1.toNat / 2 ^ 44) % 8, Nat.mod_lt _ (by decide)⟩
    rk0 := u2.1.1
    rkGL := fun i =>
      if h : i.val < 4 then u2.1.2 ⟨i.val, h⟩ else u3.1 ⟨i.val - 4, by omega⟩
    rkG5 := u3.2
    rkL := u2.2 }

def decodeHMsg (x : BitVec 256) : HMsgDecoded :=
  decodeHMsgWords (x.extractLsb' 0 64) (x.extractLsb' 64 64)
    (x.extractLsb' 128 64) (x.extractLsb' 192 64)

/-! ### Exact Constant-Fiber Theorem (`card_hmsgAccept_fiber`) and Acceptance Count -/

private def splitWords4 : BitVec 256 ≃ (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) where
  toFun x := ((x.extractLsb' 0 64, x.extractLsb' 64 64), (x.extractLsb' 128 64, x.extractLsb' 192 64))
  invFun p := (p.2.2 ++ p.2.1) ++ (p.1.2 ++ p.1.1)
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h1 : i < 128
    · rw [if_pos h1, BitVec.getLsbD_append]
      by_cases h2 : i < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 64 < 64 := by omega
        have h4 : 64 + (i - 64) = i := by omega
        simp [h3, h4]
    · rw [if_neg h1, BitVec.getLsbD_append]
      by_cases h2 : i - 128 < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']
        have h4 : 128 + (i - 128) = i := by omega
        simp [h2, h4]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 128 - 64 < 64 := by omega
        have h4 : 192 + (i - 128 - 64) = i := by omega
        simp [h3, h4]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
      rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
        Nat.add_sub_cancel_left, BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i - 128 < 64))]
      have : 192 + i - 128 - 64 = i := by omega
      rw [this]

private def hmsgW0 (t0 t1 : Fin BGS_T_MSG) (pos : Nat) (q : Nat) : Nat :=
  pos + 2 ^ 37 * (hmsgTarget t0 t1 pos + BGS_T_MSG * q)

private theorem hmsgTarget_pos (t0 t1 : Fin BGS_T_MSG) (x : Nat) :
    hmsgTarget t0 t1 (x % BGS_POS) = hmsgTarget t0 t1 x := by
  unfold hmsgTarget
  rw [show (x % BGS_POS) / 2 ^ 36 % 2 = x / 2 ^ 36 % 2 by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega)]

private theorem hmsgW0_fields (t0 t1 : Fin BGS_T_MSG) {pos q : Nat}
    (hp : pos < BGS_POS) (hq : q < BGS_GATE_LIM) :
    let n := hmsgW0 t0 t1 pos q
    n < 2 ^ 64 ∧ n % BGS_POS = pos ∧
      n / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG ∧
      n / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 n ∧ n / 2 ^ 37 / BGS_T_MSG = q := by
  dsimp only [hmsgW0]
  have ht := hmsgTarget_lt t0 t1 pos
  have he : (pos + 2 ^ 37 * (hmsgTarget t0 t1 pos + BGS_T_MSG * q)) % BGS_POS = pos := by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega)
  have ht' := hmsgTarget_pos t0 t1 (pos + 2 ^ 37 * (hmsgTarget t0 t1 pos + BGS_T_MSG * q))
  rw [he] at ht'
  refine ⟨by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega), he, by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega), ?_, by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega)⟩
  rw [← ht']
  (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega)

private theorem card_w0_fiber (t0 t1 : Fin BGS_T_MSG) (pos : Fin BGS_POS) :
    (Finset.univ.filter (fun w : BitVec 64 =>
      (w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG ∧
        w.toNat / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 w.toNat) ∧
      w.toNat % BGS_POS = pos.val)).card = BGS_GATE_LIM := by
  conv_rhs => rw [← Finset.card_range BGS_GATE_LIM]
  refine Finset.card_bij (fun w _ => w.toNat / 2 ^ 37 / BGS_T_MSG) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_range]
    have := hw.1.1
    (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega)
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hta := hmsgTarget_pos t0 t1 a.toNat
    have htb := hmsgTarget_pos t0 t1 b.toNat
    rw [ha.2] at hta
    rw [hb.2] at htb
    have ha' := ha.1.2
    have hb' := hb.1.2
    have haPos := ha.2
    have hbPos := hb.2
    exact BitVec.eq_of_toNat_eq (by (simp only [BGS_POS, BGS_GATE_LIM, BGS_T_MSG] at *; omega))
  · intro q hq
    have h := hmsgW0_fields t0 t1 pos.isLt (Finset.mem_range.mp hq)
    rcases h with ⟨h0, hp, hg, ht, hq'⟩
    refine ⟨BitVec.ofNat 64 (hmsgW0 t0 t1 pos.val q), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0]
      exact ⟨⟨hg, ht⟩, hp⟩
    · simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0] using hq'

private def packW1Low (u : Fin BGS_U) (e11 : Fin 11 → Fin 16) (eL : Fin 8) : Nat :=
  (∑ i : Fin 11, (e11 i).val * 16 ^ i.val) + 2 ^ 44 * eL.val + 2 ^ 47 * u.val

private theorem packW1Low_lt (u : Fin BGS_U) (e11 : Fin 11 → Fin 16) (eL : Fin 8) :
    packW1Low u e11 eL < 2 ^ 52 := by
  unfold packW1Low
  have h1 : (∑ i : Fin 11, (e11 i).val * 16 ^ i.val) < 16 ^ 11 := sum_base_lt 16 11 e11
  have h1' : (16 : Nat) ^ 11 = 2 ^ 44 := by decide
  have h2 := eL.isLt; have h3 := u.isLt; unfold BGS_U at h3
  omega

private theorem card_w1_fiber (u : Fin BGS_U) (e11 : Fin 11 → Fin 16) (eL : Fin 8) :
    (Finset.univ.filter (fun w1 : BitVec 64 =>
      (w1.toNat / 2 ^ 47) % BGS_U = u.val ∧
      (∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (e11 i).val) ∧
      (w1.toNat / 2 ^ 44) % 8 = eL.val)).card = 2 ^ 12 := by
  let lo := packW1Low u e11 eL
  have hlo : lo < 2 ^ 52 := packW1Low_lt u e11 eL
  have hiff (w1 : BitVec 64) :
      ((w1.toNat / 2 ^ 47) % BGS_U = u.val ∧
       (∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (e11 i).val) ∧
       (w1.toNat / 2 ^ 44) % 8 = eL.val) ↔ w1.toNat % 2 ^ 52 = lo := by
    constructor
    · rintro ⟨hu, he11, heL⟩
      have hsum : (∑ i : Fin 11, (e11 i).val * 16 ^ i.val) = w1.toNat % 2 ^ 44 := by
        have hlt : w1.toNat % 2 ^ 44 < 16 ^ 11 := by
          rw [show (16 : Nat) ^ 11 = 2 ^ 44 by decide]; exact Nat.mod_lt _ (by decide)
        rw [← pack_base_unpack 16 11 (by decide) (w1.toNat % 2 ^ 44) hlt]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← he11 i]
        have hpow16 : (16 : Nat) ^ i.val = 2 ^ (4 * i.val) := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
        rw [hpow16]
        have hdm := Nat.div_add_mod w1.toNat (2 ^ 44)
        have hpow : (2 : Nat) ^ 44 = 2 ^ (4 * i.val) * (16 * 2 ^ (44 - 4 * i.val - 4)) := by
          have : 4 * i.val + 4 + (44 - 4 * i.val - 4) = 44 := by omega
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, ← pow_add, ← Nat.add_assoc, this]
        conv_lhs => rw [← hdm, add_comm, hpow, mul_assoc, mul_assoc]
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left, ← hpow]
      have hd1 : (w1.toNat % 2 ^ 52) / 2 ^ 44 = eL.val + 8 * u.val := by
        have h1 : (w1.toNat % 2 ^ 52) / 2 ^ 44 = (w1.toNat / 2 ^ 44) % 2 ^ 8 := by
          rw [show (2 : Nat) ^ 52 = 2 ^ 44 * 2 ^ 8 by decide]
          exact Nat.mod_mul_right_div_self w1.toNat (2 ^ 44) (2 ^ 8)
        rw [h1]
        have h2 : ((w1.toNat / 2 ^ 44) % 2 ^ 8) / 8 = u.val := by
          rw [show (2 : Nat) ^ 8 = 8 * 32 by decide, Nat.mod_mul_right_div_self,
            Nat.div_div_eq_div_mul, show (2 : Nat) ^ 44 * 8 = 2 ^ 47 by decide]
          exact hu
        have h3 : ((w1.toNat / 2 ^ 44) % 2 ^ 8) % 8 = eL.val := by
          rw [show (2 : Nat) ^ 8 = 8 * 32 by decide, Nat.mod_mul_right_mod]; exact heL
        have hdm := Nat.div_add_mod ((w1.toNat / 2 ^ 44) % 2 ^ 8) 8
        omega
      have hm1 : (w1.toNat % 2 ^ 52) % 2 ^ 44 = w1.toNat % 2 ^ 44 := by
        rw [show (2 : Nat) ^ 52 = 2 ^ 44 * 2 ^ 8 by decide, Nat.mod_mul_right_mod]
      have hdm := Nat.div_add_mod (w1.toNat % 2 ^ 52) (2 ^ 44)
      have hlo_eq : lo = 2 ^ 44 * (eL.val + 8 * u.val) + w1.toNat % 2 ^ 44 := by
        dsimp only [lo, packW1Low]; rw [hsum]; ring
      rw [hlo_eq, ← hd1, ← hm1, hdm]
    · intro hmod
      have hdm := Nat.div_add_mod w1.toNat (2 ^ 52)
      have h1 : (∑ i : Fin 11, (e11 i).val * 16 ^ i.val) < 2 ^ 44 := by
        rw [show (2 : Nat) ^ 44 = 16 ^ 11 by decide]; exact sum_base_lt 16 11 e11
      have h2 : (∑ i : Fin 11, (e11 i).val * 16 ^ i.val) + 2 ^ 44 * eL.val < 2 ^ 47 := by
        have := eL.isLt; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [← hdm, hmod, show (2 : Nat) ^ 52 = 2 ^ 47 * BGS_U by decide, mul_assoc,
          Nat.mul_add_div (by decide), Nat.mul_add_mod_self_left]
        dsimp only [lo, packW1Low]
        rw [add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h2, Nat.add_zero,
          Nat.mod_eq_of_lt u.isLt]
      · intro i
        have hpow16 : (2 : Nat) ^ (4 * i.val) = 16 ^ i.val := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
        have hpow52 : (2 : Nat) ^ 52 = 2 ^ (4 * i.val) * (16 * 2 ^ (52 - 4 * i.val - 4)) := by
          have : 4 * i.val + 4 + (52 - 4 * i.val - 4) = 52 := by omega
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, ← pow_add, ← Nat.add_assoc, this]
        have hpow44 : (2 : Nat) ^ 44 = 2 ^ (4 * i.val) * (16 * 2 ^ (44 - 4 * i.val - 4)) := by
          have : 4 * i.val + 4 + (44 - 4 * i.val - 4) = 44 := by omega
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, ← pow_add, ← Nat.add_assoc, this]
        have hpow47 : (2 : Nat) ^ 47 = 2 ^ (4 * i.val) * (16 * 2 ^ (47 - 4 * i.val - 4)) := by
          have : 4 * i.val + 4 + (47 - 4 * i.val - 4) = 47 := by omega
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, ← pow_add, ← Nat.add_assoc, this]
        rw [← hdm, hmod]
        dsimp only [lo, packW1Low]
        rw [hpow52, mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide)), mul_assoc,
          Nat.mul_add_mod_self_left]
        have htail : 2 ^ 44 * eL.val + 2 ^ 47 * u.val =
            2 ^ (4 * i.val) * (16 * (2 ^ (44 - 4 * i.val - 4) * eL.val + 2 ^ (47 - 4 * i.val - 4) * u.val)) := by
          rw [hpow44, hpow47]; ring
        rw [add_assoc, htail, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left,
          hpow16]
        exact sum_base_digit 16 11 (by decide) e11 i
      · rw [← hdm, hmod, show (2 : Nat) ^ 52 = 2 ^ 44 * (8 * 32) by decide, mul_assoc,
          Nat.mul_add_div (by decide), mul_assoc, Nat.mul_add_mod_self_left]
        dsimp only [lo, packW1Low]
        rw [add_assoc, show 2 ^ 44 * eL.val + 2 ^ 47 * u.val = 2 ^ 44 * (eL.val + 8 * u.val) by ring,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt eL.isLt]
  have heq : Finset.univ.filter (fun w1 : BitVec 64 =>
      (w1.toNat / 2 ^ 47) % BGS_U = u.val ∧
      (∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (e11 i).val) ∧
      (w1.toNat / 2 ^ 44) % 8 = eL.val) =
      Finset.univ.filter (fun w1 : BitVec 64 => w1.toNat % 2 ^ 52 = lo) := by
    ext w1; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rw [heq]
  conv_rhs => rw [show (2 ^ 12 : Nat) = (Finset.univ : Finset (Fin (2 ^ 12))).card by simp]
  refine Finset.card_bij
    (fun w1 _ => ⟨w1.toNat / 2 ^ 52, by have := w1.isLt; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hd : a.toNat / 2 ^ 52 = b.toNat / 2 ^ 52 := congrArg Fin.val heq
      apply BitVec.eq_of_toNat_eq
      have d1 := Nat.div_add_mod a.toNat (2 ^ 52)
      have d2 := Nat.div_add_mod b.toNat (2 ^ 52)
      omega)
    (fun q _ => by
      let n := q.val * 2 ^ 52 + lo
      have hn : n < 2 ^ 64 := by have := q.isLt; dsimp only [n]; omega
      refine ⟨BitVec.ofNat 64 n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn, n, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo]
      · apply Fin.ext
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, n]
        rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero])

private theorem card_mod_fiber (M K r : Nat) (hM : 0 < M) (hr : r < M) (hlim : K * M < 2 ^ 64) :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat < K * M ∧ w.toNat % M = r)).card = K := by
  conv_rhs => rw [show K = (Finset.univ : Finset (Fin K)).card by simp]
  refine Finset.card_bij
    (fun w hw => ⟨w.toNat / M, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw.1)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hd : a.toNat / M = b.toNat / M := congrArg Fin.val heq
      apply BitVec.eq_of_toNat_eq
      have d1 := Nat.div_add_mod a.toNat M
      have d2 := Nat.div_add_mod b.toNat M
      rw [← d1, ← d2, hd, ha.2, hb.2])
    (fun q _ => by
      let n := q.val * M + r
      have hn_lim : n < K * M := by
        have hq : q.val + 1 ≤ K := q.isLt
        have hm := Nat.mul_le_mul_right M hq
        rw [Nat.add_mul, one_mul] at hm
        dsimp only [n]; omega
      have hn64 : n < 2 ^ 64 := lt_trans hn_lim hlim
      refine ⟨BitVec.ofNat 64 n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn64]
        refine ⟨hn_lim, ?_⟩
        dsimp only [n]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · apply Fin.ext
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, n]
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, Nat.add_zero])

set_option linter.constructorNameAsVariable false in
/-- Every decoded `d : HMsgDecoded` has EXACTLY `HMSG_FIBER_SIZE` accepted 256-bit preimages! -/
theorem card_hmsgAccept_fiber (t0 t1 : Fin BGS_T_MSG) (d : HMsgDecoded) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptFor t0 t1 x = true ∧ decodeHMsg x = d)).card =
      HMSG_FIBER_SIZE := by
  let r2 := packW2 d.rk0 (fun i => d.rkGL ⟨i.val, by omega⟩) d.rkL
  let r3 := packW3 (fun i => d.rkGL ⟨4 + i.val, by omega⟩) d.rkG5
  have hr2 : r2 < BGS_M2 := packW2_lt _ _ _
  have hr3 : r3 < BGS_M3 := packW3_lt _ _
  let S0 := Finset.univ.filter (fun w0 : BitVec 64 =>
    (w0.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG ∧
      w0.toNat / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 w0.toNat) ∧ w0.toNat % BGS_POS = d.pos.val)
  let S1 := Finset.univ.filter (fun w1 : BitVec 64 =>
    (w1.toNat / 2 ^ 47) % BGS_U = d.uInit.val ∧
    (∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (d.edges11 i).val) ∧
    (w1.toNat / 2 ^ 44) % 8 = d.edge11.val)
  let S2 := Finset.univ.filter (fun w2 : BitVec 64 => w2.toNat < BGS_LIM2 ∧ w2.toNat % BGS_M2 = r2)
  let S3 := Finset.univ.filter (fun w3 : BitVec 64 => w3.toNat < BGS_LIM3 ∧ w3.toNat % BGS_M3 = r3)
  have hiff (w0 w1 w2 w3 : BitVec 64) :
      (hmsgAcceptWordsFor t0 t1 w0 w2 w3 = true ∧ decodeHMsgWords w0 w1 w2 w3 = d) ↔
      (w0 ∈ S0 ∧ w1 ∈ S1 ∧ w2 ∈ S2 ∧ w3 ∈ S3) := by
    simp only [S0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, hmsgAcceptWordsFor, hmsgValidWords,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨h0, h2⟩, h3⟩, ht⟩, hdec⟩
      have hpos : w0.toNat % BGS_POS = d.pos.val :=
        congrArg (fun z : HMsgDecoded => z.pos.val) hdec
      have hu : (w1.toNat / 2 ^ 47) % BGS_U = d.uInit.val :=
        congrArg (fun z : HMsgDecoded => z.uInit.val) hdec
      have he11 : ∀ i : Fin 11, (w1.toNat / 2 ^ (4 * i.val)) % 16 = (d.edges11 i).val := fun i =>
        congrArg (fun z : HMsgDecoded => (z.edges11 i).val) hdec
      have heL : (w1.toNat / 2 ^ 44) % 8 = d.edge11.val :=
        congrArg (fun z : HMsgDecoded => z.edge11.val) hdec
      have hr0' : (unpackW2 (w2.toNat % BGS_M2)).1.1 = d.rk0 :=
        congrArg (fun z : HMsgDecoded => z.rk0) hdec
      have hrGL1' : (unpackW2 (w2.toNat % BGS_M2)).1.2 = fun i : Fin 4 => d.rkGL ⟨i.val, by omega⟩ := by
        funext i
        have := congrArg (fun z : HMsgDecoded => z.rkGL ⟨i.val, by omega⟩) hdec
        simpa only [decodeHMsgWords, i.isLt, ↓reduceDIte] using this
      have hrGL2' : (unpackW3 (w3.toNat % BGS_M3)).1 = fun i : Fin 5 => d.rkGL ⟨4 + i.val, by omega⟩ := by
        funext i
        have := congrArg (fun z : HMsgDecoded => z.rkGL ⟨4 + i.val, by omega⟩) hdec
        have hnot : ¬ (4 + i.val < 4) := by omega
        simp only [decodeHMsgWords, hnot, ↓reduceDIte] at this
        simpa [Nat.add_sub_cancel_left] using this
      have hrG5' : (unpackW3 (w3.toNat % BGS_M3)).2 = d.rkG5 :=
        congrArg (fun z : HMsgDecoded => z.rkG5) hdec
      have hrL' : (unpackW2 (w2.toNat % BGS_M2)).2 = d.rkL :=
        congrArg (fun z : HMsgDecoded => z.rkL) hdec
      have hw2 : w2.toNat % BGS_M2 = r2 := by
        have hp := packW2_unpackW2 (w2.toNat % BGS_M2) (Nat.mod_lt _ bgs_m2_pos)
        rw [← hp, hr0', hrGL1', hrL']
      have hw3 : w3.toNat % BGS_M3 = r3 := by
        have hp := packW3_unpackW3 (w3.toNat % BGS_M3) (Nat.mod_lt _ bgs_m3_pos)
        rw [← hp, hrGL2', hrG5']
      exact ⟨⟨⟨h0, ht⟩, hpos⟩, ⟨hu, he11, heL⟩, ⟨h2, hw2⟩, ⟨h3, hw3⟩⟩
    · rintro ⟨⟨⟨h0, ht⟩, hpos⟩, ⟨hu, he11, heL⟩, ⟨h2, hw2⟩, ⟨h3, hw3⟩⟩
      refine ⟨⟨⟨⟨h0, h2⟩, h3⟩, ht⟩, ?_⟩
      cases d with
      | mk pos u e11 eL rk0 rkGL rkG5 rkL =>
        dsimp only [r2, r3] at hw2 hw3
        simp only [decodeHMsgWords, hw2, hw3, unpackW2_packW2, unpackW3_packW3]
        congr 1
        · exact Fin.ext hpos
        · exact Fin.ext hu
        · funext i; exact Fin.ext (he11 i)
        · exact Fin.ext heL
        · funext i
          by_cases hi : i.val < 4
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
  have hbij :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptFor t0 t1 x = true ∧ decodeHMsg x = d)).card =
      ((S0 ×ˢ S1) ×ˢ (S2 ×ˢ S3)).card :=
    Finset.card_bij (fun x _ => splitWords4 x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_product]
        have h := (hiff _ _ _ _).mp hx
        exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩)
      (fun _ _ _ _ h => splitWords4.injective h)
      (fun y hy => ⟨splitWords4.symm y, by
        simp only [Finset.mem_product] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold hmsgAcceptFor decodeHMsg
        have hs := splitWords4.apply_symm_apply y
        have h1 : (splitWords4.symm y).extractLsb' 0 64 = y.1.1 := congrArg (fun z => z.1.1) hs
        have h2 : (splitWords4.symm y).extractLsb' 64 64 = y.1.2 := congrArg (fun z => z.1.2) hs
        have h3 : (splitWords4.symm y).extractLsb' 128 64 = y.2.1 := congrArg (fun z => z.2.1) hs
        have h4 : (splitWords4.symm y).extractLsb' 192 64 = y.2.2 := congrArg (fun z => z.2.2) hs
        rw [h1, h2, h3, h4]
        exact (hiff _ _ _ _).mpr ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩, splitWords4.apply_symm_apply y⟩)
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product,
    card_w0_fiber, card_w1_fiber, card_mod_fiber BGS_M2 BGS_K2 r2 bgs_m2_pos hr2 bgs_lim2_lt,
    card_mod_fiber BGS_M3 BGS_K3 r3 bgs_m3_pos hr3 bgs_lim3_lt]
  unfold HMSG_FIBER_SIZE; ring

private theorem card_acceptedW0 (t0 t1 : Fin BGS_T_MSG) :
    (Finset.univ.filter (fun w : BitVec 64 =>
      w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG ∧
      w.toNat / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 w.toNat)).card =
    BGS_GATE_LIM * BGS_POS := by
  conv_rhs => rw [← Finset.card_range (BGS_GATE_LIM * BGS_POS)]
  refine Finset.card_bij (fun w _ =>
    w.toNat / 2 ^ 37 / BGS_T_MSG * BGS_POS + w.toNat % BGS_POS) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_range]
    simp only [BGS_GATE_LIM, BGS_T_MSG, BGS_POS] at *
    omega
  · intro a ha b hb he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ep : a.toNat % BGS_POS = b.toNat % BGS_POS := by simp only [BGS_T_MSG, BGS_POS] at *; omega
    have et := hmsgTarget_pos t0 t1 a.toNat
    rw [ep, hmsgTarget_pos] at et
    apply BitVec.eq_of_toNat_eq
    simp only [BGS_T_MSG, BGS_POS] at *
    omega
  · intro x hx
    rw [Finset.mem_range] at hx
    have hp : x % BGS_POS < BGS_POS := Nat.mod_lt _ (by decide)
    have hq : x / BGS_POS < BGS_GATE_LIM := by
      exact Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hx)
    obtain ⟨hn, epos, hg, ht, eq⟩ := hmsgW0_fields t0 t1 hp hq
    refine ⟨BitVec.ofNat 64 (hmsgW0 t0 t1 (x % BGS_POS) (x / BGS_POS)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      exact ⟨hg, ht⟩
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, epos, eq]
      rw [Nat.mul_comm, Nat.div_add_mod]

private theorem card_bv64_lt (lim : Nat) (hlim : lim < 2 ^ 64) :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat < lim)).card = lim := by
  conv_rhs => rw [← Finset.card_range lim]
  refine Finset.card_bij (fun w _ => w.toNat) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
  · intro _ _ _ _ he
    exact BitVec.eq_of_toNat_eq he
  · intro n hn
    have h := Finset.mem_range.mp hn
    refine ⟨BitVec.ofNat 64 n, ?_, ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (h.trans hlim), h]

set_option linter.constructorNameAsVariable false in
/-- Acceptance has the same cardinality for every pair of carried targets. -/
theorem card_hmsgAccept (t0 t1 : Fin BGS_T_MSG) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptFor t0 t1 x = true)).card = HMSG_ACCEPT_COUNT := by
  let S0 := Finset.univ.filter (fun w : BitVec 64 =>
    w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG ∧
    w.toNat / 2 ^ 37 % BGS_T_MSG = hmsgTarget t0 t1 w.toNat)
  let S2 := Finset.univ.filter (fun w : BitVec 64 => w.toNat < BGS_LIM2)
  let S3 := Finset.univ.filter (fun w : BitVec 64 => w.toNat < BGS_LIM3)
  have hc :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptFor t0 t1 x = true)).card =
      ((S0 ×ˢ (Finset.univ : Finset (BitVec 64))) ×ˢ (S2 ×ˢ S3)).card :=
    Finset.card_bij (fun x _ => splitWords4 x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmsgAcceptFor, hmsgAcceptWordsFor,
          hmsgValidWords, Bool.and_eq_true, decide_eq_true_eq] at hx
        simp only [S0, S2, S3, splitWords4, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true]
        exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2, hx.1.2⟩)
      (fun _ _ _ _ he => splitWords4.injective he)
      (fun x hx => ⟨splitWords4.symm x, by
        simp only [S0, S2, S3, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold hmsgAcceptFor
        have hpair := splitWords4.apply_symm_apply x
        have h0 := congrArg (fun z => z.1.1) hpair
        have h2 := congrArg (fun z => z.2.1) hpair
        have h3 := congrArg (fun z => z.2.2) hpair
        change (splitWords4.symm x).extractLsb' 0 64 = x.1.1 at h0
        change (splitWords4.symm x).extractLsb' 128 64 = x.2.1 at h2
        change (splitWords4.symm x).extractLsb' 192 64 = x.2.2 at h3
        rw [h0, h2, h3]
        simp only [hmsgAcceptWordsFor, hmsgValidWords, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩, hx.1.2⟩, splitWords4.apply_symm_apply x⟩)
  have hU : (Finset.univ : Finset (BitVec 64)).card = 2 ^ 64 := by
    let e : BitVec 64 ≃ Fin (2 ^ 64) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
  rw [hc, Finset.card_product, Finset.card_product, Finset.card_product, card_acceptedW0,
    hU, card_bv64_lt _ bgs_lim2_lt, card_bv64_lt _ bgs_lim3_lt]
  rfl

theorem hmsgAcceptFor_iff (t0 t1 : Fin BGS_T_MSG) (x : BitVec 256) :
    hmsgAcceptFor t0 t1 x = true ↔
      hmsgValid x = true ∧ hmsgPayload x = hmsgTarget t0 t1 (decodeHMsg x).pos.val := by
  simp only [hmsgAcceptFor, hmsgAcceptWordsFor, hmsgPayload, hmsgValid, decodeHMsg, decodeHMsgWords,
    hmsgTarget_pos, Bool.and_eq_true, decide_eq_true_eq]

end ShrincsGolfCandidate.F139_2846.BgsCode
