-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Rows.Grid.Batch
import ShrincsGolfCandidate.CamusA156.Rows.Grid.Snap
import ShrincsGolfCandidate.CamusA156.Rows.FastClasses
import ShrincsGolfCandidate.CamusA156.Rows.FastRoute

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

noncomputable section
namespace A156.RowsClosed.Calendar8.Grid

open A156.RowsClosed.WindowSound4 (Hit)
open A156.RowsClosed.Calendar8
open A156.RowsClosed.Calendar8.Fast

/-!
# Zero-Source-Byte Certified Catalog & O(1) Static Tag / Context / Hits Indexing

1. O(1) arithmetic bijection `tagToIdx` / `tagTab` between `ValidTag` and `0..120`,
   exact `incomingIdxs` (`1` or `4` sources per non-empty tag), and `dstLaneOfIdx`.
2. Deduplicated 45-entry `ctxList` and 52-entry `hitPatterns` tables.
3. Zero-source-byte `snap_opt_nat` bit-packed catalogs per `(w, n, k)` block (`28` small
   independent kernel theorems per kind) verified against `Word.verified` via
   `Fast.cachedChunk_eq` (`RowsFastClasses`).
-/

/-! ## 1. O(1) Tag Indexing & Sparse Routing Tables -/

def tagTab : Tab Tag := Tab.ofList [] 7 tags

theorem tagTab_get (ti : Nat) (hti : ti < 121) : tagTab.get ti = tags.getD ti [] :=
  Tab.get_ofList [] 7 tags ti (by omega)

def tagToIdx : Tag → Nat
  | [] => 0
  | [a] => 1 + a
  | [a, b] => 4 + 3 * a + b
  | [a, b, c] => 13 + 9 * a + 3 * b + c
  | [a, b, c, d] => 40 + 27 * a + 9 * b + 3 * c + d
  | _ => 121

def tagPrefixIdx (ti : Nat) : Nat :=
  if ti < 40 then ti else 13 + (ti - 40) / 3

def dstTagIdx (b pi : Nat) : Nat :=
  if b ≥ 3 then 0
  else if pi = 0 then 1 + b
  else if pi < 4 then 4 + 3 * b + (pi - 1)
  else if pi < 13 then 13 + 9 * b + (pi - 4)
  else 40 + 27 * b + (pi - 13)

def dstLaneOfIdx (di : Nat) : Nat :=
  if di = 0 then 3
  else if di < 4 then di - 1
  else if di < 13 then (di - 4) / 3
  else if di < 40 then (di - 13) / 9
  else (di - 40) / 27

def incomingIdxs (di : Nat) : List Nat :=
  if di = 0 then List.range 121
  else if di < 4 then [0]
  else if di < 13 then [1 + (di - 4) % 3]
  else if di < 40 then [4 + (di - 13) % 9]
  else
    let pi := 13 + (di - 40) % 27
    [pi, 40 + 3 * (pi - 13), 40 + 3 * (pi - 13) + 1, 40 + 3 * (pi - 13) + 2]

private theorem tagToIdx_check :
    (List.range 121).all (fun ti => tagToIdx (tags.getD ti []) == ti) = true := by
  decide +kernel

private theorem tagPrefix_check :
    (List.range 121).all (fun ti =>
      (tags.getD ti []).take 3 == tags.getD (tagPrefixIdx ti) []) = true := by
  decide +kernel

private theorem dstLane_check :
    (List.range 121).all (fun di => Fast.slot (tags.getD di []) == dstLaneOfIdx di) = true := by
  decide +kernel

private theorem incoming_check :
    (List.range 121).all (fun di =>
      Fast.incoming (tags.getD di []) == (incomingIdxs di).map (fun ti => tags.getD ti [])) = true := by
  decide +kernel

private theorem incoming_nodup_check :
    (List.range 121).all (fun di => (incomingIdxs di).Nodup) = true := by
  decide +kernel

private theorem tags_len_121 : tags.length = 121 := by decide +kernel

theorem tags_eq_range_map : tags = (List.range 121).map (fun ti => tags.getD ti []) := by
  apply List.ext_getElem
  · simp [tags_len_121]
  · intro i hi1 hi2
    simp [List.getD, List.getElem?_eq_getElem hi1]

theorem tagToIdx_getD {ti : Nat} (hti : ti < 121) : tagToIdx (tags.getD ti []) = ti :=
  eq_of_beq (List.all_eq_true.mp tagToIdx_check ti (List.mem_range.mpr hti))

theorem validTag_idx {t : Tag} (ht : ValidTag t) :
    tagToIdx t < 121 ∧ tags.getD (tagToIdx t) [] = t := by
  have hmem : t ∈ tags := mem_tags_iff.mpr ht
  rw [tags_eq_range_map] at hmem
  obtain ⟨ti, hti_mem, hti_eq⟩ := List.mem_map.mp hmem
  have hti : ti < 121 := List.mem_range.mp hti_mem
  have hidx := tagToIdx_getD hti
  rw [hti_eq] at hidx
  exact ⟨by omega, by rw [hidx, hti_eq]⟩

theorem dstLaneOfIdx_eq {di : Nat} (hdi : di < 121) :
    Fast.slot (tags.getD di []) = dstLaneOfIdx di :=
  eq_of_beq (List.all_eq_true.mp dstLane_check di (List.mem_range.mpr hdi))

theorem slot_tag_getD {di : Nat} (hdi : di < 121) :
    Fast.slot (tags.getD di []) = dstLaneOfIdx di :=
  dstLaneOfIdx_eq hdi

theorem incoming_tag_getD {di : Nat} (hdi : di < 121) :
    Fast.incoming (tags.getD di []) = (incomingIdxs di).map (fun ti => tags.getD ti []) :=
  eq_of_beq (List.all_eq_true.mp incoming_check di (List.mem_range.mpr hdi))

private theorem incomingIdxs_lt_check :
    (List.range 121).all (fun di => (incomingIdxs di).all (fun ti => Nat.blt ti 121)) = true := by
  decide +kernel

theorem incomingIdxs_lt {di ti : Nat} (hdi : di < 121) (hti : ti ∈ incomingIdxs di) :
    ti < 121 :=
  Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp incomingIdxs_lt_check di (List.mem_range.mpr hdi)) ti hti)

/-! ## 2. Deduplicated `Context` Table (45 Entries) -/

structure TagCtx where
  short : Bool
  gone : Nat
  cost : Nat
  deriving DecidableEq, Repr

def tagCtxOf (t : Tag) : TagCtx := ⟨t.length < 4, firstTwo t, costly t 2⟩

def releaseOfCtx (q i nk : Nat) (late : Bool) (c : TagCtx) (isNeg1 : Bool) : Pair :=
  let r := nk - i
  let a := q - i
  let d := a - c.gone
  let b := combinations d r
  let z := combinations a r
  let m := min d c.cost
  if r = 0 then ⟨1, 0, 1⟩
  else if r > d then ⟨0, 0, 1⟩
  else if late then ⟨b, 0, z⟩
  else if isNeg1 || c.short then ⟨0, b * 2 ^ r, z⟩
  else ⟨b * (d - m) * (d + m) ^ (r - 1), b * 2 * m * (d + m) ^ (r - 1), z * d ^ r⟩

theorem releaseOfCtx_eq (q i nk : Nat) (late : Bool) (t : Tag) (key : Int) :
    releaseOfCtx q i nk late (tagCtxOf t) (decide (key = -1)) =
      release q i nk late (pay t key) := by
  by_cases h : key = -1
  · have ht : (t.take 2).length < 4 := by simp
    have hf : firstTwo (t.take 2) = firstTwo t := by simp [firstTwo, List.take_take]
    simp only [releaseOfCtx, release, pay, tagCtxOf, h, ht, hf, if_true, decide_true, Bool.true_or]
  · simp [releaseOfCtx, release, pay, tagCtxOf, h]

private def dedupList {α : Type} [DecidableEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => if x ∈ acc then dedupList xs acc else dedupList xs (x :: acc)

private def findIdxIn {α : Type} [DecidableEq α] : List α → α → Nat → Nat
  | [], _, k => k
  | y :: ys, x, k => if x = y then k else findIdxIn ys x (k + 1)

def ctxList : List TagCtx := dedupList (tags.map tagCtxOf) []

def ctxTab : Tab TagCtx := Tab.ofList ⟨true, 0, 0⟩ 6 ctxList

def tagCtxIdxList : List Nat := tags.map (fun t => findIdxIn ctxList (tagCtxOf t) 0)

def tagCtxIdxTab : Tab Nat := Tab.ofList 0 7 tagCtxIdxList

theorem ctxList_length : ctxList.length = 45 := by decide +kernel

private theorem tagCtxIdx_check :
    (List.range 121).all (fun ti =>
      let ci := tagCtxIdxList.getD ti 0
      Nat.blt ci 45 && (ctxList.getD ci ⟨true, 0, 0⟩ == tagCtxOf (tags.getD ti []))) = true := by
  decide +kernel

theorem tagCtxIdxTab_lt {ti : Nat} (hti : ti < 121) : tagCtxIdxTab.get ti < 45 := by
  rw [tagCtxIdxTab, Tab.get_ofList _ 7 _ ti (by omega)]
  have h := List.all_eq_true.mp tagCtxIdx_check ti (List.mem_range.mpr hti)
  simp only [Bool.and_eq_true] at h
  exact Nat.blt_eq.mp h.1

theorem ctxTab_tagCtxIdx {ti : Nat} (hti : ti < 121) :
    ctxTab.get (tagCtxIdxTab.get ti) = tagCtxOf (tags.getD ti []) := by
  have hlt := tagCtxIdxTab_lt hti
  rw [ctxTab, Tab.get_ofList _ 6 _ _ (by omega), tagCtxIdxTab, Tab.get_ofList _ 7 _ ti (by omega)]
  have h := List.all_eq_true.mp tagCtxIdx_check ti (List.mem_range.mpr hti)
  simp only [Bool.and_eq_true] at h
  exact eq_of_beq h.2

/-! ## 3. Canonical 52-Entry `hitPatterns` Table -/

def hitPatterns : List (List Hit) := [
  [],
  [⟨0,0,0⟩],
  [⟨0,0,1⟩],
  [⟨0,0,2⟩,⟨1,0,2⟩,⟨2,0,2⟩],
  [⟨0,0,2⟩,⟨1,0,2⟩,⟨2,1,2⟩],
  [⟨0,0,2⟩,⟨1,0,2⟩,⟨2,2,2⟩],
  [⟨0,0,2⟩,⟨1,0,2⟩],
  [⟨0,0,2⟩,⟨1,1,2⟩,⟨2,0,2⟩],
  [⟨0,0,2⟩,⟨1,1,2⟩,⟨2,1,2⟩],
  [⟨0,0,2⟩,⟨1,1,2⟩],
  [⟨0,0,2⟩,⟨1,2,2⟩,⟨2,0,2⟩],
  [⟨0,0,2⟩,⟨1,2,2⟩,⟨2,2,2⟩],
  [⟨0,0,2⟩,⟨1,2,2⟩],
  [⟨0,0,2⟩,⟨2,0,2⟩],
  [⟨0,0,2⟩,⟨2,1,2⟩],
  [⟨0,0,2⟩,⟨2,2,2⟩],
  [⟨0,1,0⟩],
  [⟨0,1,1⟩],
  [⟨0,1,2⟩,⟨1,0,2⟩,⟨2,0,2⟩],
  [⟨0,1,2⟩,⟨1,0,2⟩,⟨2,1,2⟩],
  [⟨0,1,2⟩,⟨1,0,2⟩],
  [⟨0,1,2⟩,⟨1,1,2⟩,⟨2,0,2⟩],
  [⟨0,1,2⟩,⟨1,1,2⟩,⟨2,1,2⟩],
  [⟨0,1,2⟩,⟨1,1,2⟩],
  [⟨0,1,2⟩,⟨2,0,2⟩],
  [⟨0,1,2⟩,⟨2,1,2⟩],
  [⟨0,2,0⟩],
  [⟨0,2,1⟩],
  [⟨0,2,2⟩,⟨1,0,2⟩,⟨2,0,2⟩],
  [⟨0,2,2⟩,⟨1,0,2⟩,⟨2,2,2⟩],
  [⟨0,2,2⟩,⟨1,0,2⟩],
  [⟨0,2,2⟩,⟨1,2,2⟩,⟨2,0,2⟩],
  [⟨0,2,2⟩,⟨1,2,2⟩,⟨2,2,2⟩],
  [⟨0,2,2⟩,⟨1,2,2⟩],
  [⟨0,2,2⟩,⟨2,0,2⟩],
  [⟨0,2,2⟩,⟨2,2,2⟩],
  [⟨1,0,0⟩],
  [⟨1,0,1⟩],
  [⟨1,0,2⟩,⟨2,0,2⟩],
  [⟨1,0,2⟩,⟨2,1,2⟩],
  [⟨1,0,2⟩,⟨2,2,2⟩],
  [⟨1,1,0⟩],
  [⟨1,1,1⟩],
  [⟨1,1,2⟩,⟨2,0,2⟩],
  [⟨1,1,2⟩,⟨2,1,2⟩],
  [⟨1,2,0⟩],
  [⟨1,2,1⟩],
  [⟨1,2,2⟩,⟨2,0,2⟩],
  [⟨1,2,2⟩,⟨2,2,2⟩],
  [⟨2,0,2⟩],
  [⟨2,1,2⟩],
  [⟨2,2,2⟩]
]

def hitTab : Tab (List Hit) := Tab.ofList [] 6 hitPatterns

theorem hitPatterns_length : hitPatterns.length = 52 := by decide +kernel

private def findHitIdxAux : List (List Hit) → List Hit → Nat → Option Nat
  | [], _, _ => none
  | y :: ys, x, k => if x == y then some k else findHitIdxAux ys x (k + 1)

def findHitIdx (hs : List Hit) : Option Nat :=
  findHitIdxAux hitPatterns hs 0

private theorem findHitIdxAux_spec : ∀ (ls : List (List Hit)) (x : List Hit) (k idx : Nat),
    findHitIdxAux ls x k = some idx →
    k ≤ idx ∧ idx - k < ls.length ∧ ls.getD (idx - k) [] = x := by
  intro ls; induction ls with
  | nil => intro _ _ _ h; cases h
  | cons y ys ih =>
    intro x k idx h
    unfold findHitIdxAux at h
    split at h
    · next heq =>
      cases h
      exact ⟨Nat.le_refl _, by simp, by simp [eq_of_beq heq]⟩
    · obtain ⟨h1, h2, h3⟩ := ih x (k + 1) idx h
      have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub]; exact h3

theorem findHitIdx_spec {hs : List Hit} {idx : Nat} (h : findHitIdx hs = some idx) :
    idx < 52 ∧ hitTab.get idx = hs := by
  obtain ⟨_, hlt, hget⟩ := findHitIdxAux_spec hitPatterns hs 0 idx h
  rw [Nat.sub_zero, hitPatterns_length] at hlt
  rw [Nat.sub_zero] at hget
  refine ⟨hlt, ?_⟩
  rw [hitTab, Tab.get_ofList [] 6 hitPatterns idx (by omega), hget]

/-! ## 4. Bit-Packed `GridProfile` Codec (192-Bit Lanes) -/

structure GridProfile where
  n : Nat
  k : Nat
  i : Nat
  debt : Bool
  inc : Bool
  first : Nat
  hitsIdx : Nat
  base : Nat
  extra : Nat
  deriving Repr, DecidableEq

def GridProfile.toProfile (gp : GridProfile) : Profile :=
  ⟨gp.n, gp.k, gp.i, gp.debt, gp.inc, hitTab.get gp.hitsIdx, gp.first, gp.base, gp.extra⟩

def b80Cap : Nat := Nat.shiftLeft 1 80
def m80Mask : Nat := Nat.sub b80Cap 1

private theorem b80Cap_eq : b80Cap = 2 ^ 80 := by
  unfold b80Cap; exact Nat.one_shiftLeft 80

private theorem m80Mask_eq : m80Mask = 2 ^ 80 - 1 := by
  unfold m80Mask; rw [b80Cap_eq]; rfl

def encodeProfile (r : Profile) : Option Nat :=
  match findHitIdx r.hits with
  | none => none
  | some hi =>
    match Nat.ble r.n 6 && Nat.ble r.k 6 && Nat.ble (Nat.add r.n r.k) 6 &&
          Nat.ble r.i 6 && Nat.ble r.first 2 && Nat.blt hi 64 &&
          Nat.blt r.base b80Cap && Nat.blt r.extra b80Cap with
    | true =>
      let dBit : Nat := if r.debt then 1 else 0
      let iBit : Nat := if r.inc then 1 else 0
      let v :=
        Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          r.n
          (Nat.shiftLeft r.k 3))
          (Nat.shiftLeft r.i 6))
          (Nat.shiftLeft dBit 9))
          (Nat.shiftLeft iBit 10))
          (Nat.shiftLeft r.first 11))
          (Nat.shiftLeft hi 13))
          (Nat.shiftLeft r.base 19))
          (Nat.shiftLeft r.extra 99)
      bindN v fun v => some v
    | false => none

def decodeProfile (x : Nat) : GridProfile :=
  { n := Nat.land x 7
    k := Nat.land (Nat.shiftRight x 3) 7
    i := Nat.land (Nat.shiftRight x 6) 7
    debt := Nat.beq (Nat.land (Nat.shiftRight x 9) 1) 1
    inc := Nat.beq (Nat.land (Nat.shiftRight x 10) 1) 1
    first := Nat.land (Nat.shiftRight x 11) 3
    hitsIdx := Nat.land (Nat.shiftRight x 13) 63
    base := Nat.land (Nat.shiftRight x 19) m80Mask
    extra := Nat.land (Nat.shiftRight x 99) m80Mask }

private theorem extract_field {a b c w s : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ w) :
    ((a + b * 2 ^ s + c * 2 ^ (s + w)) / 2 ^ s) % 2 ^ w = b := by
  have hpow : 2 ^ (s + w) = 2 ^ s * 2 ^ w := Nat.pow_add 2 s w
  have h1 : a + b * 2 ^ s + c * 2 ^ (s + w) = a + 2 ^ s * (b + c * 2 ^ w) := by
    rw [hpow, Nat.mul_add]; ac_rfl
  rw [h1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem add_shift_lt {a b s w : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ w) :
    a + b * 2 ^ s < 2 ^ (s + w) := by
  have h1 : a + b * 2 ^ s < 2 ^ s + b * 2 ^ s := Nat.add_lt_add_right ha _
  have h2 : 2 ^ s + b * 2 ^ s = (b + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have h3 : (b + 1) * 2 ^ s ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_right _ hb
  have h4 : 2 ^ w * 2 ^ s = 2 ^ (s + w) := by rw [Nat.mul_comm, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (h4 ▸ h3)

private theorem pack9_fields {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat}
    (h0 : a0 < 2 ^ 3) (h1 : a1 < 2 ^ 3) (h2 : a2 < 2 ^ 3)
    (h3 : a3 < 2 ^ 1) (h4 : a4 < 2 ^ 1) (h5 : a5 < 2 ^ 2)
    (h6 : a6 < 2 ^ 6) (h7 : a7 < 2 ^ 80) (h8 : a8 < 2 ^ 80) :
    let V := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 +
             a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99
    V < 2 ^ 192 ∧
    V % 2 ^ 3 = a0 ∧ (V / 2 ^ 3) % 2 ^ 3 = a1 ∧ (V / 2 ^ 6) % 2 ^ 3 = a2 ∧
    (V / 2 ^ 9) % 2 ^ 1 = a3 ∧ (V / 2 ^ 10) % 2 ^ 1 = a4 ∧ (V / 2 ^ 11) % 2 ^ 2 = a5 ∧
    (V / 2 ^ 13) % 2 ^ 6 = a6 ∧ (V / 2 ^ 19) % 2 ^ 80 = a7 ∧ (V / 2 ^ 99) % 2 ^ 80 = a8 := by
  have b6 : a0 + a1 * 2 ^ 3 < 2 ^ 6 := add_shift_lt h0 h1
  have b9 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 < 2 ^ 9 := add_shift_lt b6 h2
  have b10 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 < 2 ^ 10 := add_shift_lt b9 h3
  have b11 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 < 2 ^ 11 := add_shift_lt b10 h4
  have b13 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 < 2 ^ 13 := add_shift_lt b11 h5
  have b19 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 < 2 ^ 19 := add_shift_lt b13 h6
  have b99 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 < 2 ^ 99 := add_shift_lt b19 h7
  have b179 : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 < 2 ^ 179 := add_shift_lt b99 h8
  dsimp only
  refine ⟨Nat.lt_of_lt_of_le b179 (Nat.pow_le_pow_right (by decide) (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := extract_field (a := 0) (b := a0)
      (c := a1 + a2 * 2 ^ 3 + a3 * 2 ^ 6 + a4 * 2 ^ 7 + a5 * 2 ^ 8 + a6 * 2 ^ 10 + a7 * 2 ^ 16 + a8 * 2 ^ 96)
      (w := 3) (s := 0) (by decide) h0
    have heq : 0 + a0 * 2 ^ 0 + (a1 + a2 * 2 ^ 3 + a3 * 2 ^ 6 + a4 * 2 ^ 7 + a5 * 2 ^ 8 + a6 * 2 ^ 10 + a7 * 2 ^ 16 + a8 * 2 ^ 96) * 2 ^ (0 + 3) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; simpa using h
  · have h := extract_field (a := a0) (b := a1)
      (c := a2 + a3 * 2 ^ 3 + a4 * 2 ^ 4 + a5 * 2 ^ 5 + a6 * 2 ^ 7 + a7 * 2 ^ 13 + a8 * 2 ^ 93)
      (w := 3) (s := 3) h0 h1
    have heq : a0 + a1 * 2 ^ 3 + (a2 + a3 * 2 ^ 3 + a4 * 2 ^ 4 + a5 * 2 ^ 5 + a6 * 2 ^ 7 + a7 * 2 ^ 13 + a8 * 2 ^ 93) * 2 ^ (3 + 3) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3) (b := a2)
      (c := a3 + a4 * 2 ^ 1 + a5 * 2 ^ 2 + a6 * 2 ^ 4 + a7 * 2 ^ 10 + a8 * 2 ^ 90)
      (w := 3) (s := 6) b6 h2
    have heq : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + (a3 + a4 * 2 ^ 1 + a5 * 2 ^ 2 + a6 * 2 ^ 4 + a7 * 2 ^ 10 + a8 * 2 ^ 90) * 2 ^ (6 + 3) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6) (b := a3)
      (c := a4 + a5 * 2 ^ 1 + a6 * 2 ^ 3 + a7 * 2 ^ 9 + a8 * 2 ^ 89)
      (w := 1) (s := 9) b9 h3
    have heq : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + (a4 + a5 * 2 ^ 1 + a6 * 2 ^ 3 + a7 * 2 ^ 9 + a8 * 2 ^ 89) * 2 ^ (9 + 1) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9) (b := a4)
      (c := a5 + a6 * 2 ^ 2 + a7 * 2 ^ 8 + a8 * 2 ^ 88)
      (w := 1) (s := 10) b10 h4
    have heq : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + (a5 + a6 * 2 ^ 2 + a7 * 2 ^ 8 + a8 * 2 ^ 88) * 2 ^ (10 + 1) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10) (b := a5)
      (c := a6 + a7 * 2 ^ 6 + a8 * 2 ^ 86)
      (w := 2) (s := 11) b11 h5
    have heq : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + (a6 + a7 * 2 ^ 6 + a8 * 2 ^ 86) * 2 ^ (11 + 2) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11) (b := a6)
      (c := a7 + a8 * 2 ^ 80)
      (w := 6) (s := 13) b13 h6
    have heq : a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + (a7 + a8 * 2 ^ 80) * 2 ^ (13 + 6) =
        a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19 + a8 * 2 ^ 99 := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [heq] at h; exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13)
      (b := a7) (c := a8) (w := 80) (s := 19) b19 h7
    exact h
  · have h := extract_field (a := a0 + a1 * 2 ^ 3 + a2 * 2 ^ 6 + a3 * 2 ^ 9 + a4 * 2 ^ 10 + a5 * 2 ^ 11 + a6 * 2 ^ 13 + a7 * 2 ^ 19)
      (b := a8) (c := 0) (w := 80) (s := 99) b99 h8
    simpa [Nat.zero_mul, Nat.add_zero] using h

theorem decode_encodeProfile {r : Profile} {x : Nat} (h : encodeProfile r = some x) :
    x < 2 ^ 192 ∧ (decodeProfile x).toProfile = r ∧
    (decodeProfile x).hitsIdx < 52 ∧ (decodeProfile x).n + (decodeProfile x).k ≤ 6 ∧
    (decodeProfile x).i ≤ 6 ∧ (decodeProfile x).first ≤ 2 := by
  unfold encodeProfile at h
  cases hhi : findHitIdx r.hits with
  | none => rw [hhi] at h; cases h
  | some hi =>
    rw [hhi] at h; dsimp only at h
    cases hcond : (Nat.ble r.n 6 && Nat.ble r.k 6 && Nat.ble (Nat.add r.n r.k) 6 &&
        Nat.ble r.i 6 && Nat.ble r.first 2 && Nat.blt hi 64 &&
        Nat.blt r.base b80Cap && Nat.blt r.extra b80Cap) with
    | false => rw [hcond] at h; cases h
    | true =>
      rw [hcond] at h; dsimp only at h; rw [bindN_eq] at h
      injection h with hx; subst hx
      simp only [Bool.and_eq_true] at hcond
      have hn : r.n ≤ 6 := Nat.ble_eq.mp hcond.1.1.1.1.1.1.1
      have hk : r.k ≤ 6 := Nat.ble_eq.mp hcond.1.1.1.1.1.1.2
      have hnk : r.n + r.k ≤ 6 := Nat.ble_eq.mp hcond.1.1.1.1.1.2
      have hi_i : r.i ≤ 6 := Nat.ble_eq.mp hcond.1.1.1.1.2
      have hf : r.first ≤ 2 := Nat.ble_eq.mp hcond.1.1.1.2
      have hhi64 : hi < 64 := Nat.blt_eq.mp hcond.1.1.2
      have hb : r.base < 2 ^ 80 := by rw [← b80Cap_eq]; exact Nat.blt_eq.mp hcond.1.2
      have he : r.extra < 2 ^ 80 := by rw [← b80Cap_eq]; exact Nat.blt_eq.mp hcond.2
      have ⟨hhi52, hhit_eq⟩ := findHitIdx_spec hhi
      set dBit : Nat := if r.debt then 1 else 0
      set iBit : Nat := if r.inc then 1 else 0
      have hdBit : dBit < 2 ^ 1 := by dsimp [dBit]; split <;> decide
      have hiBit : iBit < 2 ^ 1 := by dsimp [iBit]; split <;> decide
      have hv_eq :
          Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            r.n (Nat.shiftLeft r.k 3)) (Nat.shiftLeft r.i 6)) (Nat.shiftLeft dBit 9))
            (Nat.shiftLeft iBit 10)) (Nat.shiftLeft r.first 11)) (Nat.shiftLeft hi 13))
            (Nat.shiftLeft r.base 19)) (Nat.shiftLeft r.extra 99) =
          r.n + r.k * 2 ^ 3 + r.i * 2 ^ 6 + dBit * 2 ^ 9 + iBit * 2 ^ 10 +
          r.first * 2 ^ 11 + hi * 2 ^ 13 + r.base * 2 ^ 19 + r.extra * 2 ^ 99 := by
        change r.n + (r.k <<< 3) + (r.i <<< 6) + (dBit <<< 9) + (iBit <<< 10) +
          (r.first <<< 11) + (hi <<< 13) + (r.base <<< 19) + (r.extra <<< 99) = _
        simp only [Nat.shiftLeft_eq]
      rw [hv_eq]
      set V := r.n + r.k * 2 ^ 3 + r.i * 2 ^ 6 + dBit * 2 ^ 9 + iBit * 2 ^ 10 +
        r.first * 2 ^ 11 + hi * 2 ^ 13 + r.base * 2 ^ 19 + r.extra * 2 ^ 99
      have ⟨hlt, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
        pack9_fields (a0 := r.n) (a1 := r.k) (a2 := r.i) (a5 := r.first)
          (Nat.lt_of_le_of_lt hn (by decide)) (Nat.lt_of_le_of_lt hk (by decide))
          (Nat.lt_of_le_of_lt hi_i (by decide)) hdBit hiBit
          (Nat.lt_of_le_of_lt hf (by decide)) hhi64 hb he
      have hland : ∀ u w, Nat.land u (2 ^ w - 1) = u % 2 ^ w := Nat.and_two_pow_sub_one_eq_mod
      have hshr : ∀ u s, Nat.shiftRight u s = u / 2 ^ s := Nat.shiftRight_eq_div_pow
      have hdec_n : (decodeProfile V).n = r.n := by
        unfold decodeProfile; dsimp only; rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, hland, f0]
      have hdec_k : (decodeProfile V).k = r.k := by
        unfold decodeProfile; dsimp only; rw [hshr, show (7 : Nat) = 2 ^ 3 - 1 by decide, hland, f1]
      have hdec_i : (decodeProfile V).i = r.i := by
        unfold decodeProfile; dsimp only; rw [hshr, show (7 : Nat) = 2 ^ 3 - 1 by decide, hland, f2]
      have hdec_d : (decodeProfile V).debt = r.debt := by
        unfold decodeProfile; dsimp only; rw [hshr, show (1 : Nat) = 2 ^ 1 - 1 by decide, hland, f3]
        dsimp [dBit]; cases r.debt <;> rfl
      have hdec_inc : (decodeProfile V).inc = r.inc := by
        unfold decodeProfile; dsimp only; rw [hshr, show (1 : Nat) = 2 ^ 1 - 1 by decide, hland, f4]
        dsimp [iBit]; cases r.inc <;> rfl
      have hdec_f : (decodeProfile V).first = r.first := by
        unfold decodeProfile; dsimp only; rw [hshr, show (3 : Nat) = 2 ^ 2 - 1 by decide, hland, f5]
      have hdec_hi : (decodeProfile V).hitsIdx = hi := by
        unfold decodeProfile; dsimp only; rw [hshr, show (63 : Nat) = 2 ^ 6 - 1 by decide, hland, f6]
      have hdec_b : (decodeProfile V).base = r.base := by
        unfold decodeProfile; dsimp only; rw [hshr, m80Mask_eq, hland, f7]
      have hdec_e : (decodeProfile V).extra = r.extra := by
        unfold decodeProfile; dsimp only; rw [hshr, m80Mask_eq, hland, f8]
      refine ⟨hlt, ?_, ?_, ?_, ?_, ?_⟩
      · unfold GridProfile.toProfile
        rw [hdec_n, hdec_k, hdec_i, hdec_d, hdec_inc, hdec_hi, hhit_eq, hdec_f, hdec_b, hdec_e]
      · rw [hdec_hi]; exact hhi52
      · rw [hdec_n, hdec_k]; exact hnk
      · rw [hdec_i]; exact hi_i
      · rw [hdec_f]; exact hf

/-! ## 5. Per-Block Zero-Source-Byte Packed Catalogs Verified Against `Word.verified` -/

private def encodeListOpt : List Profile → Option (List Nat)
  | [] => some []
  | r :: rs =>
    match encodeProfile r with
    | none => none
    | some x =>
      match encodeListOpt rs with
      | none => none
      | some xs => some (x :: xs)

private theorem encodeListOpt_spec : ∀ (rs : List Profile) (xs : List Nat),
    encodeListOpt rs = some xs →
    xs.length = rs.length ∧
    ∀ k < rs.length, (decodeProfile (xs.getD k 0)).toProfile = rs.getD k ⟨0,0,0,false,false,[],0,0,0⟩ ∧
      (decodeProfile (xs.getD k 0)).hitsIdx < 52 ∧
      (decodeProfile (xs.getD k 0)).n + (decodeProfile (xs.getD k 0)).k ≤ 6 ∧
      (decodeProfile (xs.getD k 0)).i ≤ 6 ∧
      (decodeProfile (xs.getD k 0)).first ≤ 2 := by
  intro rs; induction rs with
  | nil => intro xs h; unfold encodeListOpt at h; cases h; exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons r rs ih =>
    intro xs h; unfold encodeListOpt at h
    cases hr : encodeProfile r with
    | none => rw [hr] at h; cases h
    | some x =>
      rw [hr] at h
      cases hrs : encodeListOpt rs with
      | none => rw [hrs] at h; cases h
      | some ys =>
        rw [hrs] at h; cases h
        obtain ⟨hlen, hget⟩ := ih ys hrs
        have hdec := decode_encodeProfile hr
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => exact ⟨hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2⟩
        | succ k => exact hget k (by simp at hk; omega)

def unpackCatalogAux (mask192 : Nat) : Nat → Nat → List GridProfile
  | 0, _ => []
  | n + 1, acc =>
    let x := Nat.land acc mask192
    let nxt := Nat.shiftRight acc 192
    bindN nxt fun nxt =>
    decodeProfile x :: unpackCatalogAux mask192 n nxt

def unpackCatalog (len packed : Nat) : List GridProfile :=
  let m192 := Nat.sub (Nat.shiftLeft 1 192) 1
  bindN m192 fun m192 =>
  unpackCatalogAux m192 len packed

private theorem unpackCatalogAux_spec : ∀ (n packed : Nat),
    unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) n packed =
      (List.range n).map (fun k => decodeProfile (lane 192 packed k)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro packed
    unfold unpackCatalogAux
    rw [bindN_eq, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · congr 1
    · apply List.map_congr_left; intro k _
      dsimp only [Function.comp_apply]
      congr 1
      rw [lane_eq, lane_eq]
      change (packed >>> 192) / 2 ^ (k * 192) % 2 ^ 192 = packed / 2 ^ ((k + 1) * 192) % 2 ^ 192
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show 192 + k * 192 = (k + 1) * 192 by rw [Nat.succ_mul, Nat.add_comm]]

def packBlock (w : Kind) (n k : Nat) : Option Nat :=
  let rs := Fast.chunk Fast.cachedClasses w n k
  match encodeListOpt rs with
  | none => none
  | some xs =>
    let len := xs.length
    if Nat.ble len 16384 then
      match packListCheckedFast 192 xs with
      | none => none
      | some p => some (Nat.add len (Nat.shiftLeft p 16))
    else none

def unpackBlock (word : Nat) : List GridProfile :=
  let len := Nat.land word 65535
  let packed := Nat.shiftRight word 16
  unpackCatalog len packed

theorem packBlock_sound {w : Kind} {n k word : Nat} (h : packBlock w n k = some word) :
    (unpackBlock word).map GridProfile.toProfile = Word.readBlock Word.tables w n k ∧
    ∀ gp ∈ unpackBlock word,
      gp.hitsIdx < 52 ∧ gp.n + gp.k ≤ 6 ∧ gp.i ≤ 6 ∧ gp.first ≤ 2 := by
  unfold packBlock at h; dsimp only at h
  cases henc : encodeListOpt (Fast.chunk Fast.cachedClasses w n k) with
  | none => rw [henc] at h; cases h
  | some xs =>
    rw [henc] at h; dsimp only at h
    cases hle : Nat.ble xs.length 16384 with
    | false => rw [hle] at h; simp at h
    | true =>
      rw [hle] at h; simp only [↓reduceIte] at h
      cases hp : packListCheckedFast 192 xs with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h; injection h with hw; subst hw
        have hxs_le : xs.length ≤ 16384 := Nat.ble_eq.mp hle
        have hlen_lt : xs.length < 2 ^ 16 := Nat.lt_of_le_of_lt hxs_le (by decide)
        obtain ⟨hxs_len, hxs_get⟩ := encodeListOpt_spec _ xs henc
        rw [packListCheckedFast_eq 192 xs hxs_le] at hp
        have hlane := packListChecked_some hp
        have hlen_ext : Nat.land (Nat.add xs.length (Nat.shiftLeft p 16)) 65535 = xs.length := by
          change (xs.length + (p <<< 16)) &&& 65535 = xs.length
          rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
              Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlen_lt]
        have hp_ext : Nat.shiftRight (Nat.add xs.length (Nat.shiftLeft p 16)) 16 = p := by
          change (xs.length + (p <<< 16)) >>> 16 = p
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos 16), Nat.div_eq_of_lt hlen_lt, Nat.zero_add]
        have hunp : unpackBlock (Nat.add xs.length (Nat.shiftLeft p 16)) =
            (List.range xs.length).map (fun j => decodeProfile (lane 192 p j)) := by
          unfold unpackBlock unpackCatalog
          rw [hlen_ext, hp_ext, bindN_eq]
          exact unpackCatalogAux_spec xs.length p
        rw [hunp]
        constructor
        · rw [← Fast.cachedChunk_eq w n k, List.map_map]
          apply List.ext_getElem
          · simp [hxs_len]
          · intro j hj1 hj2
            have hj_len : j < xs.length := by simp at hj1; exact hj1
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
            rw [hlane j hj_len]
            have hg := (hxs_get j (by omega)).1
            rw [hg]
            simp [List.getD, List.getElem?_eq_getElem hj2]
        · intro gp hgp
          obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hgp
          have hj : j < xs.length := List.mem_range.mp hj_mem
          rw [hlane j hj]
          exact (hxs_get j (by omega)).2

macro "blk_seg " d:ident t:ident n:num k:num w:term : command =>
  `(snap_opt_nat $d := packBlock $w $n $k
    theorem $t : packBlock $w $n $k = some $d := by decide +kernel)

-- Last (28 tiny blocks)
blk_seg bl00 bl00_ok 0 0 .last
blk_seg bl01 bl01_ok 0 1 .last
blk_seg bl02 bl02_ok 0 2 .last
blk_seg bl03 bl03_ok 0 3 .last
blk_seg bl04 bl04_ok 0 4 .last
blk_seg bl05 bl05_ok 0 5 .last
blk_seg bl06 bl06_ok 0 6 .last
blk_seg bl10 bl10_ok 1 0 .last
blk_seg bl11 bl11_ok 1 1 .last
blk_seg bl12 bl12_ok 1 2 .last
blk_seg bl13 bl13_ok 1 3 .last
blk_seg bl14 bl14_ok 1 4 .last
blk_seg bl15 bl15_ok 1 5 .last
blk_seg bl20 bl20_ok 2 0 .last
blk_seg bl21 bl21_ok 2 1 .last
blk_seg bl22 bl22_ok 2 2 .last
blk_seg bl23 bl23_ok 2 3 .last
blk_seg bl24 bl24_ok 2 4 .last
blk_seg bl30 bl30_ok 3 0 .last
blk_seg bl31 bl31_ok 3 1 .last
blk_seg bl32 bl32_ok 3 2 .last
blk_seg bl33 bl33_ok 3 3 .last
blk_seg bl40 bl40_ok 4 0 .last
blk_seg bl41 bl41_ok 4 1 .last
blk_seg bl42 bl42_ok 4 2 .last
blk_seg bl50 bl50_ok 5 0 .last
blk_seg bl51 bl51_ok 5 1 .last
blk_seg bl60 bl60_ok 6 0 .last

-- ShortStart (28 tiny blocks)
blk_seg bs00 bs00_ok 0 0 .shortStart
blk_seg bs01 bs01_ok 0 1 .shortStart
blk_seg bs02 bs02_ok 0 2 .shortStart
blk_seg bs03 bs03_ok 0 3 .shortStart
blk_seg bs04 bs04_ok 0 4 .shortStart
blk_seg bs05 bs05_ok 0 5 .shortStart
blk_seg bs06 bs06_ok 0 6 .shortStart
blk_seg bs10 bs10_ok 1 0 .shortStart
blk_seg bs11 bs11_ok 1 1 .shortStart
blk_seg bs12 bs12_ok 1 2 .shortStart
blk_seg bs13 bs13_ok 1 3 .shortStart
blk_seg bs14 bs14_ok 1 4 .shortStart
blk_seg bs15 bs15_ok 1 5 .shortStart
blk_seg bs20 bs20_ok 2 0 .shortStart
blk_seg bs21 bs21_ok 2 1 .shortStart
blk_seg bs22 bs22_ok 2 2 .shortStart
blk_seg bs23 bs23_ok 2 3 .shortStart
blk_seg bs24 bs24_ok 2 4 .shortStart
blk_seg bs30 bs30_ok 3 0 .shortStart
blk_seg bs31 bs31_ok 3 1 .shortStart
blk_seg bs32 bs32_ok 3 2 .shortStart
blk_seg bs33 bs33_ok 3 3 .shortStart
blk_seg bs40 bs40_ok 4 0 .shortStart
blk_seg bs41 bs41_ok 4 1 .shortStart
blk_seg bs42 bs42_ok 4 2 .shortStart
blk_seg bs50 bs50_ok 5 0 .shortStart
blk_seg bs51 bs51_ok 5 1 .shortStart
blk_seg bs60 bs60_ok 6 0 .shortStart

-- Middle (28 tiny blocks)
blk_seg bm00 bm00_ok 0 0 .middle
blk_seg bm01 bm01_ok 0 1 .middle
blk_seg bm02 bm02_ok 0 2 .middle
blk_seg bm03 bm03_ok 0 3 .middle
blk_seg bm04 bm04_ok 0 4 .middle
blk_seg bm05 bm05_ok 0 5 .middle
blk_seg bm06 bm06_ok 0 6 .middle
blk_seg bm10 bm10_ok 1 0 .middle
blk_seg bm11 bm11_ok 1 1 .middle
blk_seg bm12 bm12_ok 1 2 .middle
blk_seg bm13 bm13_ok 1 3 .middle
blk_seg bm14 bm14_ok 1 4 .middle
blk_seg bm15 bm15_ok 1 5 .middle
blk_seg bm20 bm20_ok 2 0 .middle
blk_seg bm21 bm21_ok 2 1 .middle
blk_seg bm22 bm22_ok 2 2 .middle
blk_seg bm23 bm23_ok 2 3 .middle
blk_seg bm24 bm24_ok 2 4 .middle
blk_seg bm30 bm30_ok 3 0 .middle
blk_seg bm31 bm31_ok 3 1 .middle
blk_seg bm32 bm32_ok 3 2 .middle
blk_seg bm33 bm33_ok 3 3 .middle
blk_seg bm40 bm40_ok 4 0 .middle
blk_seg bm41 bm41_ok 4 1 .middle
blk_seg bm42 bm42_ok 4 2 .middle
blk_seg bm50 bm50_ok 5 0 .middle
blk_seg bm51 bm51_ok 5 1 .middle
blk_seg bm60 bm60_ok 6 0 .middle

-- Late (28 tiny blocks)
blk_seg bt00 bt00_ok 0 0 .late
blk_seg bt01 bt01_ok 0 1 .late
blk_seg bt02 bt02_ok 0 2 .late
blk_seg bt03 bt03_ok 0 3 .late
blk_seg bt04 bt04_ok 0 4 .late
blk_seg bt05 bt05_ok 0 5 .late
blk_seg bt06 bt06_ok 0 6 .late
blk_seg bt10 bt10_ok 1 0 .late
blk_seg bt11 bt11_ok 1 1 .late
blk_seg bt12 bt12_ok 1 2 .late
blk_seg bt13 bt13_ok 1 3 .late
blk_seg bt14 bt14_ok 1 4 .late
blk_seg bt15 bt15_ok 1 5 .late
blk_seg bt20 bt20_ok 2 0 .late
blk_seg bt21 bt21_ok 2 1 .late
blk_seg bt22 bt22_ok 2 2 .late
blk_seg bt23 bt23_ok 2 3 .late
blk_seg bt24 bt24_ok 2 4 .late
blk_seg bt30 bt30_ok 3 0 .late
blk_seg bt31 bt31_ok 3 1 .late
blk_seg bt32 bt32_ok 3 2 .late
blk_seg bt33 bt33_ok 3 3 .late
blk_seg bt40 bt40_ok 4 0 .late
blk_seg bt41 bt41_ok 4 1 .late
blk_seg bt42 bt42_ok 4 2 .late
blk_seg bt50 bt50_ok 5 0 .late
blk_seg bt51 bt51_ok 5 1 .late
blk_seg bt60 bt60_ok 6 0 .late

def gridCatalogWords : Kind → List Nat
  | .last => [bl00, bl01, bl02, bl03, bl04, bl05, bl06, bl10, bl11, bl12, bl13, bl14, bl15,
              bl20, bl21, bl22, bl23, bl24, bl30, bl31, bl32, bl33, bl40, bl41, bl42, bl50, bl51, bl60]
  | .shortStart => [bs00, bs01, bs02, bs03, bs04, bs05, bs06, bs10, bs11, bs12, bs13, bs14, bs15,
                    bs20, bs21, bs22, bs23, bs24, bs30, bs31, bs32, bs33, bs40, bs41, bs42, bs50, bs51, bs60]
  | .middle => [bm00, bm01, bm02, bm03, bm04, bm05, bm06, bm10, bm11, bm12, bm13, bm14, bm15,
                bm20, bm21, bm22, bm23, bm24, bm30, bm31, bm32, bm33, bm40, bm41, bm42, bm50, bm51, bm60]
  | .late => [bt00, bt01, bt02, bt03, bt04, bt05, bt06, bt10, bt11, bt12, bt13, bt14, bt15,
              bt20, bt21, bt22, bt23, bt24, bt30, bt31, bt32, bt33, bt40, bt41, bt42, bt50, bt51, bt60]

def gridCatalog (w : Kind) : List GridProfile :=
  (gridCatalogWords w).flatMap unpackBlock

private theorem widths_eq : Word.widths =
    [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),
     (2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,1),(6,0)] := by
  decide +kernel

private theorem flatMap_blocks_sound (w : Kind) :
    ∀ (ps : List (Nat × Nat)) (ws : List Nat),
      List.Forall₂ (fun p wd => packBlock w p.1 p.2 = some wd) ps ws →
      (ws.flatMap unpackBlock).map GridProfile.toProfile =
        ps.flatMap (fun p => Word.readBlock Word.tables w p.1 p.2) ∧
      ∀ gp ∈ ws.flatMap unpackBlock, gp.hitsIdx < 52 ∧ gp.n + gp.k ≤ 6 ∧ gp.i ≤ 6 ∧ gp.first ≤ 2 := by
  intro ps ws h
  induction h with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons hab _ ih =>
    have ⟨h1, h2⟩ := packBlock_sound hab
    constructor
    · simp only [List.flatMap_cons, List.map_append, h1, ih.1]
    · intro gp hgp
      simp only [List.flatMap_cons, List.mem_append] at hgp
      rcases hgp with ha | hb
      · exact h2 gp ha
      · exact ih.2 gp hb

private theorem gridCatalog_both (w : Kind) :
    (gridCatalog w).map GridProfile.toProfile = Word.verified w ∧
    ∀ gp ∈ gridCatalog w, gp.hitsIdx < 52 ∧ gp.n + gp.k ≤ 6 ∧ gp.i ≤ 6 ∧ gp.first ≤ 2 := by
  unfold gridCatalog Word.verified Word.cached
  rw [widths_eq]
  apply flatMap_blocks_sound
  cases w with
  | last =>
    exact .cons bl00_ok (.cons bl01_ok (.cons bl02_ok (.cons bl03_ok (.cons bl04_ok (.cons bl05_ok (.cons bl06_ok
      (.cons bl10_ok (.cons bl11_ok (.cons bl12_ok (.cons bl13_ok (.cons bl14_ok (.cons bl15_ok
      (.cons bl20_ok (.cons bl21_ok (.cons bl22_ok (.cons bl23_ok (.cons bl24_ok
      (.cons bl30_ok (.cons bl31_ok (.cons bl32_ok (.cons bl33_ok
      (.cons bl40_ok (.cons bl41_ok (.cons bl42_ok
      (.cons bl50_ok (.cons bl51_ok (.cons bl60_ok .nil)))))))))))))))))))))))))))
  | shortStart =>
    exact .cons bs00_ok (.cons bs01_ok (.cons bs02_ok (.cons bs03_ok (.cons bs04_ok (.cons bs05_ok (.cons bs06_ok
      (.cons bs10_ok (.cons bs11_ok (.cons bs12_ok (.cons bs13_ok (.cons bs14_ok (.cons bs15_ok
      (.cons bs20_ok (.cons bs21_ok (.cons bs22_ok (.cons bs23_ok (.cons bs24_ok
      (.cons bs30_ok (.cons bs31_ok (.cons bs32_ok (.cons bs33_ok
      (.cons bs40_ok (.cons bs41_ok (.cons bs42_ok
      (.cons bs50_ok (.cons bs51_ok (.cons bs60_ok .nil)))))))))))))))))))))))))))
  | middle =>
    exact .cons bm00_ok (.cons bm01_ok (.cons bm02_ok (.cons bm03_ok (.cons bm04_ok (.cons bm05_ok (.cons bm06_ok
      (.cons bm10_ok (.cons bm11_ok (.cons bm12_ok (.cons bm13_ok (.cons bm14_ok (.cons bm15_ok
      (.cons bm20_ok (.cons bm21_ok (.cons bm22_ok (.cons bm23_ok (.cons bm24_ok
      (.cons bm30_ok (.cons bm31_ok (.cons bm32_ok (.cons bm33_ok
      (.cons bm40_ok (.cons bm41_ok (.cons bm42_ok
      (.cons bm50_ok (.cons bm51_ok (.cons bm60_ok .nil)))))))))))))))))))))))))))
  | late =>
    exact .cons bt00_ok (.cons bt01_ok (.cons bt02_ok (.cons bt03_ok (.cons bt04_ok (.cons bt05_ok (.cons bt06_ok
      (.cons bt10_ok (.cons bt11_ok (.cons bt12_ok (.cons bt13_ok (.cons bt14_ok (.cons bt15_ok
      (.cons bt20_ok (.cons bt21_ok (.cons bt22_ok (.cons bt23_ok (.cons bt24_ok
      (.cons bt30_ok (.cons bt31_ok (.cons bt32_ok (.cons bt33_ok
      (.cons bt40_ok (.cons bt41_ok (.cons bt42_ok
      (.cons bt50_ok (.cons bt51_ok (.cons bt60_ok .nil)))))))))))))))))))))))))))

theorem gridCatalog_sound (w : Kind) :
    (gridCatalog w).map GridProfile.toProfile = Word.verified w :=
  (gridCatalog_both w).1

theorem gridCatalog_bounds (w : Kind) :
    ∀ gp ∈ gridCatalog w, gp.hitsIdx < 52 ∧ gp.n + gp.k ≤ 6 ∧ gp.i ≤ 6 ∧ gp.first ≤ 2 :=
  (gridCatalog_both w).2

theorem gridCatalog_hits_lt (w : Kind) :
    ∀ gp ∈ gridCatalog w, gp.hitsIdx < 52 :=
  fun gp hgp => (gridCatalog_bounds w gp hgp).1

end A156.RowsClosed.Calendar8.Grid
