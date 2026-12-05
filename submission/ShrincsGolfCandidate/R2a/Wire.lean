import ShrincsGolf
import ShrincsGolfCandidate.R2a.Bits
import ShrincsGolfCandidate.R2a.Base5
import ShrincsGolfCandidate.R2a.Params

/-!
R2a signature wire, 2920 bytes, 23360 bits, bit 0 in the low bit of byte 0.

Field order matches the 18:10 wire. Merkle lows, then chain lows, then digits in
that same node order, then the salt bits of the counter field and the layer counters. The
stream fills the 2920 bytes exactly, so there is no pad bit. The public key is not a field.
It stays the raw low 128 bits of the layer-3 root, `ShrincsGolf.PublicKey`.

* `0` message salt `R`, 112 bits
* `1 .. 4` upward path, 125 bits
* `5` layer-0 auth0, 113 bits, then auth `6 .. 13` at 125
* `14` layer-1 auth0, 112 bits, then auth `15 .. 23` at 125
* `24` layer-2 auth0, 113 bits, then auth `25 .. 32` at 125
* `33` layer-3 auth0, 114 bits, then auth `34 .. 41` at 125
* `42 .. 96` BGS chain nodes, 126 bits
* `97 .. 116` layer-0 WOTS, `117 .. 138` layer 1, `139 .. 158` layer 2, `159 .. 181` layer 3
* `182 .. 187` six limbs of 27 digits in 63 bits, low digit in the low place
* `188` tail limb of 19 digits in 45 bits
* `189` FTS field, 17 bits: the salt bits hashed in the counter position of `H_MSG` (the signer's
  search position is folded into the salt `R`, so no search counter is sent)
* `190 .. 193` layer counters, 23, 23, 23, 22 bits
* `194` end of stream, width 0 (the 2921-byte wire had a pad bit here; the field is kept so the
  field indices do not move, and it always reads 0)

Digit `i` is the base-5 digit of node field `i + 1`. A limb at least `5^27` or
`5^19` is rejected.
-/

macro "peel_if" : tactic =>
  `(tactic| repeat (first
      | rw [if_neg (by omega)]
      | rw [dif_neg (by omega)]
      | rw [if_pos (by omega)]
      | rw [dif_pos (by omega)]))

namespace ShrincsGolfCandidate.R2a.Wire

open ShrincsGolfCandidate.R2a.Params
open ShrincsGolfCandidate.R2a.Bits
open ShrincsGolfCandidate.R2a.Base5

@[ext]
structure Sig where
  r : BitVec 112
  upath : Fin 4 → BitVec 125
  bgs : Fin 55 → BitVec 126
  wots : (l : Fin 4) → Fin (chainLen l) → BitVec 126
  auth0 : (l : Fin 4) → BitVec (auth0Width l)
  authRest : (l : Fin 4) → Fin (height l - 1) → BitVec 125
  digits : Fin 181 → Fin 5
  ctrFts : BitVec 17
  ctr : (l : Fin 4) → BitVec (ctrBits l)

def wotsAt : Fin 4 → Nat
  | ⟨0, _⟩ => 97
  | ⟨1, _⟩ => 117
  | ⟨2, _⟩ => 139
  | ⟨3, _⟩ => 159

def auth0At : Fin 4 → Nat
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 14
  | ⟨2, _⟩ => 24
  | ⟨3, _⟩ => 33

def authRestAt : Fin 4 → Nat
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 25
  | ⟨3, _⟩ => 34

def ctrAt : Fin 4 → Nat
  | ⟨0, _⟩ => 190
  | ⟨1, _⟩ => 191
  | ⟨2, _⟩ => 192
  | ⟨3, _⟩ => 193

def widthAt (k : Nat) : Nat :=
  if k = 0 then 112
  else if k < 5 then 125
  else if k = 5 then 113
  else if k < 14 then 125
  else if k = 14 then 112
  else if k < 24 then 125
  else if k = 24 then 113
  else if k < 33 then 125
  else if k = 33 then 114
  else if k < 42 then 125
  else if k < 182 then 126
  else if k < 188 then 63
  else if k = 188 then 45
  else if k = 189 then 17
  else if k = 190 then 23
  else if k = 191 then 23
  else if k = 192 then 23
  else if k = 193 then 22
  else 0

def fieldAt (s : Sig) (k : Nat) : Nat × Nat :=
  if k = 0 then (s.r.toNat, 112)
  else if hk : k < 5 then ((s.upath ⟨k - 1, by omega⟩).toNat, 125)
  else if k = 5 then ((s.auth0 0).toNat, 113)
  else if hk : k < 14 then
    ((s.authRest 0 (Fin.cast (by decide) (⟨k - 6, by omega⟩ : Fin 8))).toNat, 125)
  else if k = 14 then ((s.auth0 1).toNat, 112)
  else if hk : k < 24 then
    ((s.authRest 1 (Fin.cast (by decide) (⟨k - 15, by omega⟩ : Fin 9))).toNat, 125)
  else if k = 24 then ((s.auth0 2).toNat, 113)
  else if hk : k < 33 then
    ((s.authRest 2 (Fin.cast (by decide) (⟨k - 25, by omega⟩ : Fin 8))).toNat, 125)
  else if k = 33 then ((s.auth0 3).toNat, 114)
  else if hk : k < 42 then
    ((s.authRest 3 (Fin.cast (by decide) (⟨k - 34, by omega⟩ : Fin 8))).toNat, 125)
  else if hk : k < 97 then ((s.bgs ⟨k - 42, by omega⟩).toNat, 126)
  else if hk : k < 117 then
    ((s.wots 0 (Fin.cast (by decide) (⟨k - 97, by omega⟩ : Fin 20))).toNat, 126)
  else if hk : k < 139 then
    ((s.wots 1 (Fin.cast (by decide) (⟨k - 117, by omega⟩ : Fin 22))).toNat, 126)
  else if hk : k < 159 then
    ((s.wots 2 (Fin.cast (by decide) (⟨k - 139, by omega⟩ : Fin 20))).toNat, 126)
  else if hk : k < 182 then
    ((s.wots 3 (Fin.cast (by decide) (⟨k - 159, by omega⟩ : Fin 23))).toNat, 126)
  else if hk : k < 188 then (packGroup s.digits ⟨k - 182, by omega⟩, 63)
  else if k = 188 then (packGroup s.digits 6, 45)
  else if k = 189 then (s.ctrFts.toNat, 17)
  else if k = 190 then ((s.ctr 0).toNat, 23)
  else if k = 191 then ((s.ctr 1).toNat, 23)
  else if k = 192 then ((s.ctr 2).toNat, 23)
  else if k = 193 then ((s.ctr 3).toNat, 22)
  else (0, 0)

def valueAt (s : Sig) (k : Nat) : Nat := (fieldAt s k).1

theorem valueAt_r (s : Sig) : valueAt s 0 = s.r.toNat := by
  simp [valueAt, fieldAt]

theorem valueAt_upath (s : Sig) (i : Fin 4) :
    valueAt s (1 + i.val) = (s.upath i).toNat := by
  have hi := i.isLt
  simp only [valueAt, fieldAt]
  peel_if
  apply congrArg (fun t : Fin 4 => (s.upath t).toNat)
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem valueAt_auth0 (s : Sig) (l : Fin 4) :
    valueAt s (auth0At l) = (s.auth0 l).toNat := by
  fin_cases l <;> simp only [auth0At, valueAt, fieldAt] <;> peel_if <;> try rfl

theorem valueAt_authRest (s : Sig) (l : Fin 4) (j : Fin (height l - 1)) :
    valueAt s (authRestAt l + j.val) = (s.authRest l j).toNat := by
  fin_cases l <;> have hj := j.isLt <;> simp only [height, authRestAt] at hj ⊢ <;>
    simp only [valueAt, fieldAt] <;> peel_if <;>
    apply congrArg (fun t => (s.authRest _ t).toNat) <;> apply Fin.ext <;>
    simp only [Fin.val_cast, Fin.val_mk] <;> omega

theorem valueAt_bgs (s : Sig) (i : Fin 55) :
    valueAt s (42 + i.val) = (s.bgs i).toNat := by
  have hi := i.isLt
  simp only [valueAt, fieldAt]
  peel_if
  apply congrArg (fun t : Fin 55 => (s.bgs t).toNat)
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem valueAt_wots (s : Sig) (l : Fin 4) (j : Fin (chainLen l)) :
    valueAt s (wotsAt l + j.val) = (s.wots l j).toNat := by
  fin_cases l <;> have hj := j.isLt <;> simp only [chainLen, wotsAt] at hj ⊢ <;>
    simp only [valueAt, fieldAt] <;> peel_if <;>
    apply congrArg (fun t => (s.wots _ t).toNat) <;> apply Fin.ext <;>
    simp only [Fin.val_cast, Fin.val_mk] <;> omega

def lowLimb (i : Fin 6) : Fin 7 := ⟨i.val, by have := i.isLt; omega⟩

theorem valueAt_group (s : Sig) (i : Fin 6) :
    valueAt s (182 + i.val) = packGroup s.digits (lowLimb i) := by
  have hi := i.isLt
  simp only [valueAt, fieldAt]
  peel_if
  apply congrArg (fun t : Fin 7 => packGroup s.digits t)
  apply Fin.ext
  simp only [lowLimb, Fin.val_mk]
  omega

theorem valueAt_tail (s : Sig) : valueAt s 188 = packGroup s.digits 6 := by
  simp only [valueAt, fieldAt]
  peel_if
  try rfl

theorem valueAt_fts (s : Sig) : valueAt s 189 = s.ctrFts.toNat := by
  simp only [valueAt, fieldAt]
  peel_if
  try rfl

theorem valueAt_ctr (s : Sig) (l : Fin 4) :
    valueAt s (ctrAt l) = (s.ctr l).toNat := by
  fin_cases l <;> simp only [ctrAt, valueAt, fieldAt] <;> peel_if <;> try rfl

theorem valueAt_pad (s : Sig) : valueAt s 194 = 0 := by
  simp only [valueAt, fieldAt]
  peel_if
  try rfl

def widths : List Nat := List.ofFn (fun i : Fin 195 => widthAt i.val)

def pairs (s : Sig) : List (Nat × Nat) :=
  List.ofFn (fun i : Fin 195 => (valueAt s i.val, widthAt i.val))

def sumSlice (start len : Nat) : Nat :=
  match len with
  | 0 => 0
  | len + 1 => widthAt start + sumSlice (start + 1) len

private theorem sumWidths_shift (start n : Nat) :
    sumWidths (List.ofFn (fun i : Fin n => widthAt (start + i.val))) = sumSlice start n := by
  induction n generalizing start with
  | zero =>
    rw [List.ofFn_zero, sumWidths, sumSlice]
  | succ n ih =>
    rw [List.ofFn_succ, sumWidths]
    have hfun : (fun i : Fin n => widthAt (start + i.succ.val)) =
        fun i => widthAt (start + 1 + i.val) := by
      funext i
      apply congrArg widthAt
      rw [Fin.val_succ]
      omega
    rw [hfun, ih (start + 1)]
    simp only [sumSlice, Fin.val_zero, Nat.add_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
private theorem sumSlice_stream : sumSlice 0 195 = streamBits := by
  decide

theorem widths_sum : sumWidths widths = streamBits := by
  have h := sumWidths_shift 0 195
  simpa only [widths, Nat.zero_add, sumSlice_stream] using h

private theorem width_upath (i : Fin 4) : widthAt (1 + i.val) = 125 := by
  fin_cases i <;> decide

private theorem width_auth0 (l : Fin 4) : widthAt (auth0At l) = auth0Width l := by
  fin_cases l <;> decide

private theorem width_authRest (l : Fin 4) (j : Fin (height l - 1)) :
    widthAt (authRestAt l + j.val) = 125 := by
  fin_cases l <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
private theorem width_bgs (i : Fin 55) : widthAt (42 + i.val) = 126 := by
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
private theorem width_wots (l : Fin 4) (j : Fin (chainLen l)) :
    widthAt (wotsAt l + j.val) = 126 := by
  fin_cases l <;> fin_cases j <;> decide

private theorem width_group (i : Fin 6) : widthAt (182 + i.val) = 63 := by
  fin_cases i <;> decide

private theorem width_ctr (l : Fin 4) : widthAt (ctrAt l) = ctrBits l := by
  fin_cases l <;> decide

private theorem castVal {n m : Nat} (h : n = m) (a : Nat) (ha : a < n) :
    ((Fin.cast h (⟨a, ha⟩ : Fin n)) : Nat) = a := by
  rw [Fin.val_cast]

theorem value_lt (s : Sig) (k : Nat) (hk : k < 195) : valueAt s k < 2 ^ widthAt k := by
  by_cases h0 : k = 0
  · subst h0
    rw [valueAt_r]
    have hw : widthAt 0 = 112 := by decide
    simpa only [hw] using s.r.isLt
  by_cases h5 : k < 5
  · let i : Fin 4 := ⟨k - 1, by omega⟩
    have hk' : k = 1 + i.val := by have : i.val = k - 1 := rfl; omega
    rw [hk', valueAt_upath]
    simpa only [width_upath i] using (s.upath i).isLt
  by_cases he5 : k = 5
  · subst he5
    rw [show (5 : Nat) = auth0At 0 by decide, valueAt_auth0]
    simpa only [width_auth0 0] using (s.auth0 0).isLt
  by_cases h14 : k < 14
  · let j : Fin (height 0 - 1) := Fin.cast (by decide) (⟨k - 6, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 6 := castVal (by decide) (k - 6) (by omega)
    have hk' : k = authRestAt 0 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simpa only [width_authRest 0 j] using (s.authRest 0 j).isLt
  by_cases he14 : k = 14
  · subst he14
    rw [show (14 : Nat) = auth0At 1 by decide, valueAt_auth0]
    simpa only [width_auth0 1] using (s.auth0 1).isLt
  by_cases h24 : k < 24
  · let j : Fin (height 1 - 1) := Fin.cast (by decide) (⟨k - 15, by omega⟩ : Fin 9)
    have hv : (j : Nat) = k - 15 := castVal (by decide) (k - 15) (by omega)
    have hk' : k = authRestAt 1 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simpa only [width_authRest 1 j] using (s.authRest 1 j).isLt
  by_cases he24 : k = 24
  · subst he24
    rw [show (24 : Nat) = auth0At 2 by decide, valueAt_auth0]
    simpa only [width_auth0 2] using (s.auth0 2).isLt
  by_cases h33 : k < 33
  · let j : Fin (height 2 - 1) := Fin.cast (by decide) (⟨k - 25, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 25 := castVal (by decide) (k - 25) (by omega)
    have hk' : k = authRestAt 2 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simpa only [width_authRest 2 j] using (s.authRest 2 j).isLt
  by_cases he33 : k = 33
  · subst he33
    rw [show (33 : Nat) = auth0At 3 by decide, valueAt_auth0]
    simpa only [width_auth0 3] using (s.auth0 3).isLt
  by_cases h42 : k < 42
  · let j : Fin (height 3 - 1) := Fin.cast (by decide) (⟨k - 34, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 34 := castVal (by decide) (k - 34) (by omega)
    have hk' : k = authRestAt 3 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simpa only [width_authRest 3 j] using (s.authRest 3 j).isLt
  by_cases h97 : k < 97
  · let i : Fin 55 := ⟨k - 42, by omega⟩
    have hk' : k = 42 + i.val := by have : i.val = k - 42 := rfl; omega
    rw [hk', valueAt_bgs]
    simpa only [width_bgs i] using (s.bgs i).isLt
  by_cases h117 : k < 117
  · let j : Fin (chainLen 0) := Fin.cast (by decide) (⟨k - 97, by omega⟩ : Fin 20)
    have hv : (j : Nat) = k - 97 := castVal (by decide) (k - 97) (by omega)
    have hk' : k = wotsAt 0 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simpa only [width_wots 0 j] using (s.wots 0 j).isLt
  by_cases h139 : k < 139
  · let j : Fin (chainLen 1) := Fin.cast (by decide) (⟨k - 117, by omega⟩ : Fin 22)
    have hv : (j : Nat) = k - 117 := castVal (by decide) (k - 117) (by omega)
    have hk' : k = wotsAt 1 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simpa only [width_wots 1 j] using (s.wots 1 j).isLt
  by_cases h159 : k < 159
  · let j : Fin (chainLen 2) := Fin.cast (by decide) (⟨k - 139, by omega⟩ : Fin 20)
    have hv : (j : Nat) = k - 139 := castVal (by decide) (k - 139) (by omega)
    have hk' : k = wotsAt 2 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simpa only [width_wots 2 j] using (s.wots 2 j).isLt
  by_cases h182 : k < 182
  · let j : Fin (chainLen 3) := Fin.cast (by decide) (⟨k - 159, by omega⟩ : Fin 23)
    have hv : (j : Nat) = k - 159 := castVal (by decide) (k - 159) (by omega)
    have hk' : k = wotsAt 3 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simpa only [width_wots 3 j] using (s.wots 3 j).isLt
  by_cases h188 : k < 188
  · let i6 : Fin 6 := ⟨k - 182, by omega⟩
    have hk' : k = 182 + i6.val := by have : i6.val = k - 182 := rfl; omega
    rw [hk', valueAt_group]
    have hv : (lowLimb i6).val = i6.val := by simp only [lowLimb, Fin.val_mk]
    have hne : (lowLimb i6).val ≠ 6 := by rw [hv]; omega
    have h := packGroup_width s.digits (lowLimb i6)
    rw [groupWidth, if_neg hne] at h
    simpa only [width_group i6] using h
  by_cases he188 : k = 188
  · subst he188
    rw [valueAt_tail]
    have hw : widthAt 188 = 45 := by decide
    have h := packGroup_width s.digits 6
    have hv6 : ((6 : Fin 7) : Nat) = 6 := by decide
    rw [groupWidth, hv6, if_pos rfl] at h
    simpa only [hw] using h
  by_cases he189 : k = 189
  · subst he189
    rw [valueAt_fts]
    have hw : widthAt 189 = 17 := by decide
    simpa only [hw] using s.ctrFts.isLt
  by_cases he190 : k = 190
  · subst he190
    rw [show (190 : Nat) = ctrAt 0 by decide, valueAt_ctr]
    simpa only [width_ctr 0] using (s.ctr 0).isLt
  by_cases he191 : k = 191
  · subst he191
    rw [show (191 : Nat) = ctrAt 1 by decide, valueAt_ctr]
    simpa only [width_ctr 1] using (s.ctr 1).isLt
  by_cases he192 : k = 192
  · subst he192
    rw [show (192 : Nat) = ctrAt 2 by decide, valueAt_ctr]
    simpa only [width_ctr 2] using (s.ctr 2).isLt
  by_cases he193 : k = 193
  · subst he193
    rw [show (193 : Nat) = ctrAt 3 by decide, valueAt_ctr]
    simpa only [width_ctr 3] using (s.ctr 3).isLt
  · have hk194 : k = 194 := by omega
    subst hk194
    rw [valueAt_pad]
    have hw : widthAt 194 = 0 := by decide
    simp only [hw]
    decide

theorem pairs_bounded (s : Sig) : ∀ p ∈ pairs s, p.1 < 2 ^ p.2 := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact value_lt s i.val i.isLt

def encodeNat (s : Sig) : Nat := cat (pairs s)

theorem map_snd_pairs (s : Sig) : (pairs s).map Prod.snd = widths := by
  simp only [pairs, widths, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rfl

theorem encodeNat_lt (s : Sig) : encodeNat s < 2 ^ streamBits := by
  have h := cat_lt (pairs s) (pairs_bounded s)
  simpa [encodeNat, map_snd_pairs s, widths_sum] using h

def encode (s : Sig) : ShrincsGolf.Bytes S := BitVec.ofNat streamBits (encodeNat s)

theorem encode_toNat (s : Sig) : (encode s).toNat = encodeNat s := by
  unfold encode
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encodeNat_lt s)]

def read (n k : Nat) : Nat := (split widths n).getD k 0

private theorem getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  have hs : l[i]? = some (l[i]'h) := (List.getElem?_eq_some_iff).2 ⟨h, rfl⟩
  simp [List.getD, hs]

private theorem split_getD_lt (ws : List Nat) (n k : Nat) (hk : k < ws.length) :
    (split ws n).getD k 0 < 2 ^ (ws.getD k 0) := by
  induction ws generalizing n k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [split, List.getD_cons_zero]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | succ k =>
      have hk' : k < ws.length := by simp at hk; omega
      simpa only [split, List.getD_cons_succ] using ih (n / 2 ^ w) k hk'

private theorem widths_getD (k : Nat) (hk : k < 195) : widths.getD k 0 = widthAt k := by
  have hlen : k < widths.length := by
    simpa only [widths, List.length_ofFn] using hk
  rw [getD_eq_getElem widths k 0 hlen]
  simp only [widths, List.getElem_ofFn]

theorem read_lt (n k : Nat) (hk : k < 195) : read n k < 2 ^ widthAt k := by
  have hlen : k < widths.length := by
    simpa only [widths, List.length_ofFn] using hk
  simpa only [read, widths_getD k hk] using split_getD_lt widths n k hlen

theorem read_encode (s : Sig) (k : Nat) (hk : k < 195) :
    read (encodeNat s) k = valueAt s k := by
  have hs := split_cat (pairs s) (pairs_bounded s)
  rw [map_snd_pairs s] at hs
  have hlen : k < ((pairs s).map Prod.fst).length := by
    simpa only [pairs, List.length_map, List.length_ofFn] using hk
  have hget : ((pairs s).map Prod.fst).getD k 0 = valueAt s k := by
    rw [getD_eq_getElem _ _ _ hlen]
    simp only [pairs, List.getElem_map, List.getElem_ofFn]
  simpa only [read, encodeNat, hs] using hget

def limbIndex (i : Fin 7) : Nat := if i.val = 6 then 188 else 182 + i.val

def digitLimbs (n : Nat) : Fin 7 → Nat := fun i => read n (limbIndex i)

def canonical (n : Nat) : Bool :=
  decide (read n 182 < 5 ^ 27 ∧ read n 183 < 5 ^ 27 ∧ read n 184 < 5 ^ 27 ∧
    read n 185 < 5 ^ 27 ∧ read n 186 < 5 ^ 27 ∧ read n 187 < 5 ^ 27 ∧
    read n 188 < 5 ^ 19 ∧ read n 194 = 0)

theorem canonical_iff (n : Nat) :
    canonical n = true ↔
      read n 182 < 5 ^ 27 ∧ read n 183 < 5 ^ 27 ∧ read n 184 < 5 ^ 27 ∧
        read n 185 < 5 ^ 27 ∧ read n 186 < 5 ^ 27 ∧ read n 187 < 5 ^ 27 ∧
        read n 188 < 5 ^ 19 ∧ read n 194 = 0 := by
  simp [canonical, decide_eq_true_eq]

theorem digitLimbs_bound (n : Nat) (h : canonical n = true) (i : Fin 7) :
    digitLimbs n i < 5 ^ groupLen i := by
  rcases (canonical_iff n).mp h with ⟨h182, h183, h184, h185, h186, h187, h188, _⟩
  fin_cases i
  · simpa [digitLimbs, limbIndex, groupLen] using h182
  · simpa [digitLimbs, limbIndex, groupLen] using h183
  · simpa [digitLimbs, limbIndex, groupLen] using h184
  · simpa [digitLimbs, limbIndex, groupLen] using h185
  · simpa [digitLimbs, limbIndex, groupLen] using h186
  · simpa [digitLimbs, limbIndex, groupLen] using h187
  · simpa [digitLimbs, limbIndex, groupLen] using h188

def sigOf (n : Nat) : Sig where
  r := BitVec.ofNat 112 (read n 0)
  upath := fun i => BitVec.ofNat 125 (read n (1 + i.val))
  bgs := fun i => BitVec.ofNat 126 (read n (42 + i.val))
  wots := fun l j => BitVec.ofNat 126 (read n (wotsAt l + j.val))
  auth0 := fun l => BitVec.ofNat (auth0Width l) (read n (auth0At l))
  authRest := fun l j => BitVec.ofNat 125 (read n (authRestAt l + j.val))
  digits := unpackGroups (digitLimbs n)
  ctrFts := BitVec.ofNat 17 (read n 189)
  ctr := fun l => BitVec.ofNat (ctrBits l) (read n (ctrAt l))

def decode? (b : ShrincsGolf.Bytes S) : Option Sig :=
  if canonical b.toNat then some (sigOf b.toNat) else none

private theorem ofNat_toNat_self {w : Nat} (v : BitVec w) : BitVec.ofNat w v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem read_low_limb (s : Sig) (i : Fin 6) :
    read (encodeNat s) (182 + i.val) < 5 ^ 27 := by
  have hi := i.isLt
  rw [read_encode s (182 + i.val) (by omega), valueAt_group s i]
  have hne : (lowLimb i).val ≠ 6 := by
    simp only [lowLimb, Fin.val_mk]
    omega
  have h := packGroup_lt s.digits (lowLimb i)
  rw [groupLen, if_neg hne] at h
  exact h

theorem canonical_encode (s : Sig) : canonical (encodeNat s) = true := by
  rw [canonical_iff]
  refine ⟨read_low_limb s ⟨0, by decide⟩, read_low_limb s ⟨1, by decide⟩,
    read_low_limb s ⟨2, by decide⟩, read_low_limb s ⟨3, by decide⟩,
    read_low_limb s ⟨4, by decide⟩, read_low_limb s ⟨5, by decide⟩, ?_, ?_⟩
  · rw [read_encode s 188 (by decide), valueAt_tail]
    simpa [groupLen] using packGroup_lt s.digits ⟨6, by decide⟩
  · rw [read_encode s 194 (by decide), valueAt_pad]

theorem sigOf_encode (s : Sig) : sigOf (encodeNat s) = s := by
  apply Sig.ext
  · simp only [sigOf]
    rw [(read_encode s 0 (by decide)).trans (valueAt_r s)]
    exact ofNat_toNat_self s.r
  · funext i
    simp only [sigOf]
    have hi := i.isLt
    rw [(read_encode s (1 + i.val) (by omega)).trans (valueAt_upath s i)]
    exact ofNat_toNat_self (s.upath i)
  · funext i
    simp only [sigOf]
    have hi := i.isLt
    rw [(read_encode s (42 + i.val) (by omega)).trans (valueAt_bgs s i)]
    exact ofNat_toNat_self (s.bgs i)
  · funext l j
    simp only [sigOf]
    have hk : wotsAt l + j.val < 195 := by
      fin_cases l <;> have hj := j.isLt <;> simp [wotsAt, chainLen] at hj ⊢ <;> omega
    rw [(read_encode s (wotsAt l + j.val) hk).trans (valueAt_wots s l j)]
    exact ofNat_toNat_self (s.wots l j)
  · funext l
    simp only [sigOf]
    have hk : auth0At l < 195 := by fin_cases l <;> decide
    rw [(read_encode s (auth0At l) hk).trans (valueAt_auth0 s l)]
    exact ofNat_toNat_self (s.auth0 l)
  · funext l j
    simp only [sigOf]
    have hk : authRestAt l + j.val < 195 := by
      fin_cases l <;> have hj := j.isLt <;> simp [authRestAt, height] at hj ⊢ <;> omega
    rw [(read_encode s (authRestAt l + j.val) hk).trans (valueAt_authRest s l j)]
    exact ofNat_toNat_self (s.authRest l j)
  · funext n
    simp only [sigOf]
    have hlimbs : digitLimbs (encodeNat s) = fun i => packGroup s.digits i := by
      funext i
      fin_cases i
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 182 (by decide)).trans (valueAt_group s ⟨0, by decide⟩)
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 183 (by decide)).trans (valueAt_group s ⟨1, by decide⟩)
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 184 (by decide)).trans (valueAt_group s ⟨2, by decide⟩)
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 185 (by decide)).trans (valueAt_group s ⟨3, by decide⟩)
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 186 (by decide)).trans (valueAt_group s ⟨4, by decide⟩)
      · simpa [digitLimbs, limbIndex, lowLimb, Fin.val_mk] using
          (read_encode s 187 (by decide)).trans (valueAt_group s ⟨5, by decide⟩)
      · simpa [digitLimbs, limbIndex, Fin.val_ofNat] using
          (read_encode s 188 (by decide)).trans (valueAt_tail s)
    rw [hlimbs]
    exact congrFun (unpack_pack s.digits) n
  · simp only [sigOf]
    rw [(read_encode s 189 (by decide)).trans (valueAt_fts s)]
    exact ofNat_toNat_self s.ctrFts
  · funext l
    simp only [sigOf]
    have hk : ctrAt l < 195 := by fin_cases l <;> decide
    rw [(read_encode s (ctrAt l) hk).trans (valueAt_ctr s l)]
    exact ofNat_toNat_self (s.ctr l)

theorem decode_encode (s : Sig) : decode? (encode s) = some s := by
  simp only [decode?]
  rw [encode_toNat, if_pos (canonical_encode s), sigOf_encode]

private theorem mod_read (n k w : Nat) (hk : k < 195) (hw : widthAt k = w) :
    read n k % 2 ^ w = read n k :=
  Nat.mod_eq_of_lt (hw ▸ read_lt n k hk)

theorem valueAt_sigOf (n : Nat) (hcan : canonical n = true) (k : Nat) (hk : k < 195) :
    valueAt (sigOf n) k = read n k := by
  by_cases h0 : k = 0
  · subst h0
    rw [valueAt_r]
    simp only [sigOf, BitVec.toNat_ofNat]
    exact mod_read n 0 112 (by decide) (by decide)
  by_cases h5 : k < 5
  · let i : Fin 4 := ⟨k - 1, by omega⟩
    have hk' : k = 1 + i.val := by have : i.val = k - 1 := rfl; omega
    rw [hk', valueAt_upath]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show 1 + i.val = k from hk'.symm]
    exact mod_read n k 125 hk (hk'.symm ▸ width_upath i)
  by_cases he5 : k = 5
  · subst he5
    rw [show (5 : Nat) = auth0At 0 by decide, valueAt_auth0]
    simp only [sigOf, auth0At, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 5 = auth0Width 0 := by decide
      simpa only [hw] using read_lt n 5 (by decide)
  by_cases h14 : k < 14
  · let j : Fin (height 0 - 1) := Fin.cast (by decide) (⟨k - 6, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 6 := castVal (by decide) (k - 6) (by omega)
    have hk' : k = authRestAt 0 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show authRestAt 0 + j.val = k from hk'.symm]
    exact mod_read n k 125 hk (hk'.symm ▸ width_authRest 0 j)
  by_cases he14 : k = 14
  · subst he14
    rw [show (14 : Nat) = auth0At 1 by decide, valueAt_auth0]
    simp only [sigOf, auth0At, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 14 = auth0Width 1 := by decide
      simpa only [hw] using read_lt n 14 (by decide)
  by_cases h24 : k < 24
  · let j : Fin (height 1 - 1) := Fin.cast (by decide) (⟨k - 15, by omega⟩ : Fin 9)
    have hv : (j : Nat) = k - 15 := castVal (by decide) (k - 15) (by omega)
    have hk' : k = authRestAt 1 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show authRestAt 1 + j.val = k from hk'.symm]
    exact mod_read n k 125 hk (hk'.symm ▸ width_authRest 1 j)
  by_cases he24 : k = 24
  · subst he24
    rw [show (24 : Nat) = auth0At 2 by decide, valueAt_auth0]
    simp only [sigOf, auth0At, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 24 = auth0Width 2 := by decide
      simpa only [hw] using read_lt n 24 (by decide)
  by_cases h33 : k < 33
  · let j : Fin (height 2 - 1) := Fin.cast (by decide) (⟨k - 25, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 25 := castVal (by decide) (k - 25) (by omega)
    have hk' : k = authRestAt 2 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show authRestAt 2 + j.val = k from hk'.symm]
    exact mod_read n k 125 hk (hk'.symm ▸ width_authRest 2 j)
  by_cases he33 : k = 33
  · subst he33
    rw [show (33 : Nat) = auth0At 3 by decide, valueAt_auth0]
    simp only [sigOf, auth0At, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 33 = auth0Width 3 := by decide
      simpa only [hw] using read_lt n 33 (by decide)
  by_cases h42 : k < 42
  · let j : Fin (height 3 - 1) := Fin.cast (by decide) (⟨k - 34, by omega⟩ : Fin 8)
    have hv : (j : Nat) = k - 34 := castVal (by decide) (k - 34) (by omega)
    have hk' : k = authRestAt 3 + j.val := by simp only [authRestAt, hv]; omega
    rw [hk', valueAt_authRest]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show authRestAt 3 + j.val = k from hk'.symm]
    exact mod_read n k 125 hk (hk'.symm ▸ width_authRest 3 j)
  by_cases h97 : k < 97
  · let i : Fin 55 := ⟨k - 42, by omega⟩
    have hk' : k = 42 + i.val := by have : i.val = k - 42 := rfl; omega
    rw [hk', valueAt_bgs]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show 42 + i.val = k from hk'.symm]
    exact mod_read n k 126 hk (hk'.symm ▸ width_bgs i)
  by_cases h117 : k < 117
  · let j : Fin (chainLen 0) := Fin.cast (by decide) (⟨k - 97, by omega⟩ : Fin 20)
    have hv : (j : Nat) = k - 97 := castVal (by decide) (k - 97) (by omega)
    have hk' : k = wotsAt 0 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show wotsAt 0 + j.val = k from hk'.symm]
    exact mod_read n k 126 hk (hk'.symm ▸ width_wots 0 j)
  by_cases h139 : k < 139
  · let j : Fin (chainLen 1) := Fin.cast (by decide) (⟨k - 117, by omega⟩ : Fin 22)
    have hv : (j : Nat) = k - 117 := castVal (by decide) (k - 117) (by omega)
    have hk' : k = wotsAt 1 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show wotsAt 1 + j.val = k from hk'.symm]
    exact mod_read n k 126 hk (hk'.symm ▸ width_wots 1 j)
  by_cases h159 : k < 159
  · let j : Fin (chainLen 2) := Fin.cast (by decide) (⟨k - 139, by omega⟩ : Fin 20)
    have hv : (j : Nat) = k - 139 := castVal (by decide) (k - 139) (by omega)
    have hk' : k = wotsAt 2 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show wotsAt 2 + j.val = k from hk'.symm]
    exact mod_read n k 126 hk (hk'.symm ▸ width_wots 2 j)
  by_cases h182 : k < 182
  · let j : Fin (chainLen 3) := Fin.cast (by decide) (⟨k - 159, by omega⟩ : Fin 23)
    have hv : (j : Nat) = k - 159 := castVal (by decide) (k - 159) (by omega)
    have hk' : k = wotsAt 3 + j.val := by simp only [wotsAt, hv]; omega
    rw [hk', valueAt_wots]
    simp only [sigOf, BitVec.toNat_ofNat]
    rw [show wotsAt 3 + j.val = k from hk'.symm]
    exact mod_read n k 126 hk (hk'.symm ▸ width_wots 3 j)
  by_cases h188 : k < 188
  · let i6 : Fin 6 := ⟨k - 182, by omega⟩
    have hk' : k = 182 + i6.val := by have : i6.val = k - 182 := rfl; omega
    rw [hk', valueAt_group]
    dsimp only [sigOf]
    rw [pack_unpack (digitLimbs n) (digitLimbs_bound n hcan) (lowLimb i6)]
    have hli : limbIndex (lowLimb i6) = k := by
      have hv : (lowLimb i6).val = k - 182 := by simp only [lowLimb, Fin.val_mk]; omega
      simp only [limbIndex, hv]
      rw [if_neg (by omega : k - 182 ≠ 6)]
      omega
    simp only [digitLimbs, hli]
    rw [hk']
  by_cases he188 : k = 188
  · subst he188
    rw [valueAt_tail]
    dsimp only [sigOf]
    rw [pack_unpack (digitLimbs n) (digitLimbs_bound n hcan) 6]
    have hv6 : ((6 : Fin 7) : Nat) = 6 := by decide
    simp only [digitLimbs, limbIndex, hv6, if_true]
  by_cases he189 : k = 189
  · subst he189
    rw [valueAt_fts]
    simp only [sigOf, BitVec.toNat_ofNat]
    exact mod_read n 189 17 (by decide) (by decide)
  by_cases he190 : k = 190
  · subst he190
    rw [show (190 : Nat) = ctrAt 0 by decide, valueAt_ctr]
    simp only [sigOf, ctrAt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 190 = ctrBits 0 := by decide
      simpa only [hw] using read_lt n 190 (by decide)
  by_cases he191 : k = 191
  · subst he191
    rw [show (191 : Nat) = ctrAt 1 by decide, valueAt_ctr]
    simp only [sigOf, ctrAt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 191 = ctrBits 1 := by decide
      simpa only [hw] using read_lt n 191 (by decide)
  by_cases he192 : k = 192
  · subst he192
    rw [show (192 : Nat) = ctrAt 2 by decide, valueAt_ctr]
    simp only [sigOf, ctrAt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 192 = ctrBits 2 := by decide
      simpa only [hw] using read_lt n 192 (by decide)
  by_cases he193 : k = 193
  · subst he193
    rw [show (193 : Nat) = ctrAt 3 by decide, valueAt_ctr]
    simp only [sigOf, ctrAt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt <| by
      have hw : widthAt 193 = ctrBits 3 := by decide
      simpa only [hw] using read_lt n 193 (by decide)
  · have hk194 : k = 194 := by omega
    subst hk194
    rw [valueAt_pad]
    exact ((canonical_iff n).mp hcan).2.2.2.2.2.2.2.symm

private theorem encodeNat_eq_of_reads (s : Sig) (n : Nat) (hn : n < 2 ^ sumWidths widths)
    (hv : ∀ k, k < 195 → valueAt s k = read n k) : encodeNat s = n := by
  rw [encodeNat, ← cat_split widths n hn]
  congr 1
  apply List.ext_getElem
  · simp only [pairs, widths, split_length, List.length_zip, List.length_ofFn, Nat.min_self]
  · intro i hi hz
    simp only [List.getElem_zip, pairs, List.getElem_ofFn]
    apply Prod.ext
    · have hi195 : i < 195 := by
        simpa only [pairs, List.length_ofFn] using hi
      have hL : i < (split widths n).length := List.lt_length_left_of_zip hz
      rw [← getD_eq_getElem (split widths n) i 0 hL]
      exact hv i hi195
    · simp only [widths, List.getElem_ofFn]

theorem encode_decode (b : ShrincsGolf.Bytes S) (s : Sig) (h : decode? b = some s) :
    encode s = b := by
  simp only [decode?] at h
  split at h
  · cases h
    rename_i hcan
    apply BitVec.eq_of_toNat_eq
    rw [encode_toNat]
    apply encodeNat_eq_of_reads (sigOf b.toNat) b.toNat
    · rw [widths_sum]
      exact b.isLt
    · intro k hk
      exact valueAt_sigOf b.toNat hcan k hk
  · cases h

end ShrincsGolfCandidate.R2a.Wire
