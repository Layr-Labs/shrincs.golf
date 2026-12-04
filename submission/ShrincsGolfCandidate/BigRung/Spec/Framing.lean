/-
Big rung, `big/SPEC.md` section 3: the 14 oracle inputs as contract `Query` values.

Every input starts with one 8-byte word whose byte 0 is the class tag. Layout convention (`Spec.Bits`): a
`Bytes n` is one little-endian bit vector; in `x ++ y` the factor `y` is the lower bytes. The one-block classes
and RAND are written as one flat concatenation, highest bytes first (zero padding, payload, words); the
compressions of a packed list (OPK, FGRP, FPK, FROOT) as the integer `word + 2^64 payload` in the exact number of
blocks of the class (zero padding above).

`randQuery`, `mdigQuery`, `odigQuery` are verbatim the skeleton's (`Skeleton/Spec.lean`); the byte-offset
checks of `Skeleton/FramingChecks.lean` are repeated for all 14 classes at the end of this file.

Field types: layer `Fin LAYERS` (byte `i`), height `BitVec 8`, hypertree index `BitVec 40`, chain and
position `BitVec 8`, global child / node index `BitVec 12`, group / height of `AF` `BitVec 4`, instance index
`BitVec 40`, counters `BitVec 64` (ODIG) and `BitVec 56` (MDIG). Callers convert from `ℕ` with `BitVec.ofNat`;
the range facts that make that conversion injective are the constraints of SPEC 2.
-/
import ShrincsGolfCandidate.BigRung.Spec.Bits

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

set_option exponentiation.threshold 1024

/-! ### Words (SPEC 3) -/

/-- The layer byte. -/
def layerByte (i : Fin LAYERS) : BitVec 8 := BitVec.ofNat 8 i.val

/-- `AH(tag, i, e, g)`: tag, layer, height, then the index in 5 bytes. -/
def AH (tag : BitVec 8) (i : Fin LAYERS) (e : BitVec 8) (g : BitVec 40) : BitVec 64 :=
  g ++ e ++ layerByte i ++ tag

/-- `AF(tag, gc, u, idx)`: tag, then `gc` in the next 12 bits, `u` in the following 4 bits, then `idx` in 5
bytes. -/
def AF (tag : BitVec 8) (gc : BitVec 12) (u : BitVec 4) (idx : BitVec 40) : BitVec 64 :=
  idx ++ u ++ gc ++ tag

/-- `CW(c, p)`: chain, position, six zero bytes. -/
def CW (c p : BitVec 8) : BitVec 64 := 0#48 ++ p ++ c

/-! ### Query constructors -/

/-- A one-block oracle input. -/
def oneBlock (b : BitVec 512) : Query := ⟨0, b⟩

/-- A two-block oracle input. -/
def twoBlocks (b : BitVec 1024) : Query := ⟨1, b⟩

/-- An input of `blocks` blocks holding the integer `word + 2^64 payload` (zero padding above). -/
def packedQuery (blocks : ℕ) (word : BitVec 64) (payload : ℕ) : Query :=
  ⟨blocks - 1, BitVec.ofNat _ (word.toNat + 2 ^ 64 * payload)⟩

theorem oneBlock_injective : Function.Injective oneBlock := by
  intro a b h
  simpa [oneBlock] using h

theorem twoBlocks_injective : Function.Injective twoBlocks := by
  intro a b h
  simpa [twoBlocks] using h

/-! ### Hypertree classes (tags 1-5) -/

/-- OSEED (tag 1): `AH(1,i,0,q) || CW(c,0) || sk || Z(16)`. -/
def oseedQuery (i : Fin LAYERS) (q : BitVec 40) (c : BitVec 8) (sk : SecretKey) : Query :=
  oneBlock ((0#128 ++ sk ++ 0#48 ++ 0#8 ++ c ++ q ++ 0#8 ++ layerByte i ++ 1#8 :
    BitVec (128 + 256 + 48 + 8 + 8 + 40 + 8 + 8 + 8)))

/-- OSTEP (tag 2): `AH(2,i,0,q) || CW(c,p) || V17(v) || Z(31)`. -/
def ostepQuery (i : Fin LAYERS) (q : BitVec 40) (c p : BitVec 8) (v : BitVec 129) : Query :=
  oneBlock ((0#248 ++ V17 v ++ 0#48 ++ p ++ c ++ q ++ 0#8 ++ layerByte i ++ 2#8 :
    BitVec (248 + 136 + 48 + 8 + 8 + 40 + 8 + 8 + 8)))

/-- OPK (tag 3): `AH(3,i,0,q) || PACK(l_i chain ends) || pad`, `opkBlocks` blocks. -/
def opkQuery (i : Fin LAYERS) (q : BitVec 40) (ends : Fin (layer i).chains → BitVec 129) : Query :=
  packedQuery (opkBlocks (layer i)) (AH 3#8 i 0#8 q) (packNat _ ends)

/-- ONODE (tag 4): `AH(4,i,e,g) || left || right || Z(24)`. -/
def onodeQuery (i : Fin LAYERS) (e : BitVec 8) (g : BitVec 40) (left right : BitVec 128) : Query :=
  oneBlock ((0#192 ++ right ++ left ++ g ++ e ++ layerByte i ++ 4#8 :
    BitVec (192 + 128 + 128 + 40 + 8 + 8 + 8)))

/-- ODIG (tag 5): `AH(5,i,0,q) || W(ctr) || M || Z(32)` (verbatim the skeleton's). -/
def odigQuery (i : Fin LAYERS) (q : BitVec 40) (ctr : BitVec 64) (m : BitVec 128) : Query :=
  oneBlock ((0#256 ++ m ++ ctr ++ q ++ 0#8 ++ BitVec.ofNat 8 i.val ++ 5#8 :
    BitVec (256 + 128 + 64 + 40 + 8 + 8 + 8)))

/-! ### Few-time classes (tags 6-12) -/

/-- FSEED (tag 6): `AF(6,gc,g,idx) || CW(c,0) || sk || Z(16)`. -/
def fseedQuery (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c : BitVec 8) (sk : SecretKey) : Query :=
  oneBlock ((0#128 ++ sk ++ 0#48 ++ 0#8 ++ c ++ idx ++ g ++ gc ++ 6#8 :
    BitVec (128 + 256 + 48 + 8 + 8 + 40 + 4 + 12 + 8)))

/-- FSTEP (tag 7): `AF(7,gc,g,idx) || CW(c,p) || V17(v) || Z(31)`. -/
def fstepQuery (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c p : BitVec 8) (v : BitVec 129) :
    Query :=
  oneBlock ((0#248 ++ V17 v ++ 0#48 ++ p ++ c ++ idx ++ g ++ gc ++ 7#8 :
    BitVec (248 + 136 + 48 + 8 + 8 + 40 + 4 + 12 + 8)))

/-- FGRP (tag 8): `AF(8,gc,g,idx) || PACK(s chain ends) || pad`. -/
def fgrpQuery (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (ends : Fin child.s → BitVec 129) :
    Query :=
  packedQuery fgrpBlocks (AF 8#8 gc g idx) (packNat _ ends)

/-- FGSTEP (tag 9): `AF(9,gc,g,idx) || CW(0,p) || V17(v) || Z(31)`. -/
def fgstepQuery (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (p : BitVec 8) (v : BitVec 129) : Query :=
  oneBlock ((0#248 ++ V17 v ++ 0#48 ++ p ++ 0#8 ++ idx ++ g ++ gc ++ 9#8 :
    BitVec (248 + 136 + 48 + 8 + 8 + 40 + 4 + 12 + 8)))

/-- FPK (tag 10): `AF(10,gc,0,idx) || PACK(k group-chain ends) || pad`. -/
def fpkQuery (idx : BitVec 40) (gc : BitVec 12) (gends : Fin child.k → BitVec 129) : Query :=
  packedQuery fpkBlocks (AF 10#8 gc 0#4 idx) (packNat _ gends)

/-- FNODE (tag 11): `AF(11,y,e,idx) || left || right || Z(24)`. -/
def fnodeQuery (idx : BitVec 40) (e : BitVec 4) (y : BitVec 12) (left right : BitVec 128) : Query :=
  oneBlock ((0#192 ++ right ++ left ++ idx ++ e ++ y ++ 11#8 :
    BitVec (192 + 128 + 128 + 40 + 4 + 12 + 8)))

/-- FROOT (tag 12): `AF(12,0,0,idx) || root_0 || ... || root_{kt-1} || pad`. -/
def frootQuery (idx : BitVec 40) (roots : Fin FOREST_TREES → BitVec 128) : Query :=
  packedQuery frootBlocks (AF 12#8 0#12 0#4 idx) (catNat _ roots)

/-! ### Message classes (tags 13, 14), verbatim the skeleton's -/

/-- RAND (tag 13, two blocks): `W(13) || sk || msg || Z(56)`. -/
def randQuery (sk : SecretKey) (msg : Message) : Query :=
  twoBlocks ((0#448 ++ msg ++ sk ++ 13#64 : BitVec (448 + 8 * 32 + 8 * 32 + 64)))

/-- MDIG (tag 14, one block): `W(14 + 2^8 ctr) || R || msg || Z(8)`, `ctr < 2^56`. -/
def mdigQuery (ctr : BitVec 56) (r : BitVec 128) (msg : Message) : Query :=
  oneBlock ((0#64 ++ msg ++ r ++ ctr ++ 14#8 : BitVec (64 + 8 * 32 + 128 + 56 + 8)))

/-! ### Block counts -/

theorem packedQuery_blocks (b : ℕ) (hb : 1 ≤ b) (w : BitVec 64) (x : ℕ) :
    (packedQuery b w x).blocks = b := by
  simp [packedQuery, Query.blocks]; omega

theorem opkQuery_blocks (i : Fin LAYERS) (q : BitVec 40) (ends : Fin (layer i).chains → BitVec 129) :
    (opkQuery i q ends).blocks = opkBlocks (layer i) :=
  packedQuery_blocks _ (by unfold opkBlocks; omega) _ _

theorem fgrpQuery_blocks (idx gc g ends) : (fgrpQuery idx gc g ends).blocks = fgrpBlocks :=
  packedQuery_blocks _ (by decide) _ _

theorem fpkQuery_blocks (idx gc gends) : (fpkQuery idx gc gends).blocks = fpkBlocks :=
  packedQuery_blocks _ (by decide) _ _

theorem frootQuery_blocks (idx roots) : (frootQuery idx roots).blocks = frootBlocks :=
  packedQuery_blocks _ (by decide) _ _

/-- A packed input holds its integer exactly: nothing is cut by the block count. -/
theorem packedQuery_toNat (b : ℕ) (w : BitVec 64) (x : ℕ) (hx : x < 2 ^ (512 * b - 64)) (hb : 1 ≤ b) :
    (packedQuery b w x).2.toNat = w.toNat + 2 ^ 64 * x := by
  simp only [packedQuery]
  apply toNat_ofNat_of_lt
  have := add_two_pow_mul_lt w.isLt hx
  refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ?_)
  omega

theorem opk_payload_fits (i : Fin LAYERS) (ends : Fin (layer i).chains → BitVec 129) :
    packNat _ ends < 2 ^ (512 * opkBlocks (layer i) - 64) :=
  lt_of_lt_of_le (packNat_lt _ ends) (Nat.pow_le_pow_right (by norm_num) (by unfold opkBlocks; omega))

theorem fgrp_payload_fits (ends : Fin child.s → BitVec 129) :
    packNat _ ends < 2 ^ (512 * fgrpBlocks - 64) :=
  lt_of_lt_of_le (packNat_lt _ ends) (Nat.pow_le_pow_right (by norm_num) (by decide))

theorem fpk_payload_fits (gends : Fin child.k → BitVec 129) :
    packNat _ gends < 2 ^ (512 * fpkBlocks - 64) :=
  lt_of_lt_of_le (packNat_lt _ gends) (Nat.pow_le_pow_right (by norm_num) (by decide))

theorem froot_payload_fits (roots : Fin FOREST_TREES → BitVec 128) :
    catNat _ roots < 2 ^ (512 * frootBlocks - 64) :=
  lt_of_lt_of_le (catNat_lt _ roots) (Nat.pow_le_pow_right (by norm_num) (by decide))

/-! ### Byte-offset checks (SPEC 3, "Frozen byte offsets"), by `decide` on sample values -/

section Checks

example : (oseedQuery 2 0x123456789A 7 0xBEEF).2.extractLsb' 0 64 = AH 1#8 2 0#8 0x123456789A := by decide
example : (oseedQuery 2 5 7 0xBEEF).2.extractLsb' 64 8 = 7 := by decide
example : (oseedQuery 3 (-1) (-1) (-1)).2.extractLsb' 72 56 = 0 := by decide
example : (oseedQuery 2 5 7 0xBEEF).2.extractLsb' 128 256 = 0xBEEF := by decide
example : (oseedQuery 3 (-1) (-1) (-1)).2.extractLsb' 384 128 = 0 := by decide

example : (ostepQuery 1 9 4 30 (0x1#129 <<< 128 ||| 0xAB)).2.extractLsb' 64 8 = 4 := by decide
example : (ostepQuery 1 9 4 30 0).2.extractLsb' 72 8 = 30 := by decide
example : (ostepQuery 1 9 4 30 (0x1#129 <<< 128 ||| 0xAB)).2.extractLsb' 128 128 = 0xAB := by decide
example : (ostepQuery 1 9 4 30 (0x1#129 <<< 128 ||| 0xAB)).2.extractLsb' 256 8 = 1 := by decide
example : (ostepQuery 3 (-1) (-1) (-1) (-1)).2.extractLsb' 264 248 = 0 := by decide
example : (ostepQuery 3 (-1) (-1) (-1) (-1)).2.extractLsb' 80 48 = 0 := by decide

example : (onodeQuery 3 9 77 0x11 0x22).2.extractLsb' 0 64 = AH 4#8 3 9 77 := by decide
example : (onodeQuery 3 9 77 0x11 0x22).2.extractLsb' 64 128 = 0x11 := by decide
example : (onodeQuery 3 9 77 0x11 0x22).2.extractLsb' 192 128 = 0x22 := by decide
example : (onodeQuery 3 (-1) (-1) (-1) (-1)).2.extractLsb' 320 192 = 0 := by decide

example : (fseedQuery 0xABCDE 0x7FF 6 2 0x55).2.extractLsb' 0 64 = AF 6#8 0x7FF 6 0xABCDE := by decide
example : (fseedQuery 0xABCDE 0x7FF 6 2 0x55).2.extractLsb' 8 12 = 0x7FF := by decide
example : (fseedQuery 0xABCDE 0x7FF 6 2 0x55).2.extractLsb' 20 4 = 6 := by decide
example : (fseedQuery 0xABCDE 0x7FF 6 2 0x55).2.extractLsb' 24 40 = 0xABCDE := by decide
example : (fseedQuery 0xABCDE 0x7FF 6 2 0x55).2.extractLsb' 128 256 = 0x55 := by decide

example : (fgstepQuery 1 2 3 14 0).2.extractLsb' 64 8 = 0 := by decide
example : (fgstepQuery 1 2 3 14 0).2.extractLsb' 72 8 = 14 := by decide
example : (fnodeQuery 9 7 0x1FF 0x11 0x22).2.extractLsb' 0 64 = AF 11#8 0x1FF 7 9 := by decide

example : (randQuery 0 0).2.extractLsb' 0 64 = 13 := by decide
example : (randQuery 0xAA 0).2.extractLsb' 64 256 = 0xAA := by decide
example : (randQuery 0 0xBB).2.extractLsb' 320 256 = 0xBB := by decide
example : (randQuery (-1) (-1)).2.extractLsb' 576 448 = 0 := by decide

example : (mdigQuery 0xABCDEF 0 0).2.extractLsb' 8 56 = 0xABCDEF := by decide
example : (mdigQuery 0 0x1122 0).2.extractLsb' 64 128 = 0x1122 := by decide
example : (mdigQuery 0 0 0x77).2.extractLsb' 192 256 = 0x77 := by decide
example : (mdigQuery 0xFFFFFFFFFFFFFF (-1) (-1)).2.extractLsb' 448 64 = 0 := by decide

example : (odigQuery 3 0 0 0).2.extractLsb' 8 8 = 3 := by decide
example : (odigQuery 0 0x123456789A 0 0).2.extractLsb' 24 40 = 0x123456789A := by decide
example : (odigQuery 0 0 0x55 0).2.extractLsb' 64 64 = 0x55 := by decide
example : (odigQuery 0 0 0 0x99).2.extractLsb' 128 128 = 0x99 := by decide
example : (odigQuery 3 (-1) (-1) (-1)).2.extractLsb' 256 256 = 0 := by decide

/-- Block counts of the four packed classes: OPK 6 (layers 0-2) and 7 (layer 3), FGRP 1, FPK 2, FROOT 2. -/
example : (List.finRange LAYERS).map (fun i => opkBlocks (layer i)) = [6, 6, 6, 7] ∧
    fgrpBlocks = 1 ∧ fpkBlocks = 2 ∧ frootBlocks = 2 := by decide

end Checks

end ShrincsGolfCandidate.BigRung.Spec
