/-
M.Lib.Frames (MLIB). The framing bridge: the doublewords the programs put in a hash buffer, read as the
contract's `Query` (`queryOfWords`, what `HC.query` / `HN.query` / `SEED.query` / `STEPS.stepInputs`
return), ARE `Spec.Framing`'s input of the class concerned. One lemma per class layout:

* step format (CB, HC): `stepWords w0 c p v = [w0, CW(c,p), lo(v) in two words, W(x(v)), 0, 0, 0]`:
  `ostep_words` (w0 = AH(2,i,0,q)), `fstep_words` (AF(7,gc,g,idx)), `fgstep_words` (AF(9,..), c = 0);
  `stepCB_stepWords`: one STEPS iteration maps `stepWords w0 c p v` to `stepWords w0 c (p+1) (T129 a)`
  for the answer `a` of exactly that input;
* seed format (CB, SEED): `oseed_words`, `fseed_words`;
* node format (NB, HN): `onode_words`, `fnode_words`; ODIG (DB): `odig_words`; MDIG (MB): `mdig_words`;
  RAND (RB, two blocks): `rand_words`;
* packed classes (OPK, FGRP, FPK in PB / GB / FB): `packed_words` for any number of values.

All by arithmetic on `toNat` (`toNat_append_add`), no bit blasting.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.STEPS
import ShrincsGolfCandidate.BigRung.Spec.Framing

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec

set_option exponentiation.threshold 1200

/-! ### Arithmetic of concatenations and word lists -/

theorem toNat_append_add {n m : ℕ} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = 2 ^ m * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq, mul_comm]

theorem wordsToNat_lt (ws : List Word) : wordsToNat ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => simp [wordsToNat]
  | cons w ws ih =>
    simp only [wordsToNat, List.length_cons, Nat.mul_succ, pow_add]
    have := w.isLt
    nlinarith [Nat.one_le_two_pow (n := 64 * ws.length)]

theorem wordsToNat_append (a b : List Word) :
    wordsToNat (a ++ b) = wordsToNat a + 2 ^ (64 * a.length) * wordsToNat b := by
  induction a with
  | nil => simp [wordsToNat]
  | cons w a ih =>
    simp only [List.cons_append, wordsToNat, ih, List.length_cons, Nat.mul_succ, pow_add]
    ring

theorem toNat_zero' (n : ℕ) : (0 : BitVec n).toNat = 0 := rfl

theorem bit_toNat {n : ℕ} (v : BitVec n) (k : ℕ) : (v.getLsbD k).toNat = v.toNat / 2 ^ k % 2 := by
  rw [← BitVec.testBit_toNat, Nat.toNat_testBit]

theorem queryOfWords_val (n : ℕ) (ws : List Word) (h : ws.length = 8 * (n + 1)) :
    (queryOfWords n ws).2.toNat = wordsToNat ws := by
  simp only [queryOfWords]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wordsToNat_lt ws; rw [h] at this; convert this using 2; ring)]

/-- `W(b)`: the doubleword holding one bit. -/
def W (b : Bool) : Word := (BitVec.ofBool b).setWidth 64

/-- The `k`-th doubleword of a 256-bit value. -/
def word256 (x : BitVec 256) (k : ℕ) : Word := x.extractLsb' (64 * k) 64

/-! ### Step format -/

/-- The chain buffer in step format: `W0, CW(c,p), lo(v), W(x(v)), 0^24`. -/
def stepWords (w0 : Word) (c p : BitVec 8) (v : BitVec 129) : List Word :=
  [w0, CW c p, (lo v).extractLsb' 0 64, (lo v).extractLsb' 64 64, W (xbit v), 0, 0, 0]

theorem ostep_words (i : Fin LAYERS) (q : BitVec 40) (c p : BitVec 8) (v : BitVec 129) :
    queryOfWords 0 (stepWords (AH 2#8 i 0#8 q) c p v) = ostepQuery i q c p v := by
  simp only [stepWords, queryOfWords, ostepQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, CW, W, V17, lo, xbit, layerByte, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt; have := q.isLt; have := c.isLt; have := p.isLt
  rw [bit_toNat]
  simp only [toNat_zero']
  omega

theorem fstep_words (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c p : BitVec 8) (v : BitVec 129) :
    queryOfWords 0 (stepWords (AF 7#8 gc g idx) c p v) = fstepQuery idx gc g c p v := by
  simp only [stepWords, queryOfWords, fstepQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AF, CW, W, V17, lo, xbit, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt; have := idx.isLt; have := gc.isLt; have := g.isLt; have := c.isLt; have := p.isLt
  rw [bit_toNat]
  simp only [toNat_zero']
  omega

theorem fgstep_words (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (p : BitVec 8) (v : BitVec 129) :
    queryOfWords 0 (stepWords (AF 9#8 gc g idx) 0 p v) = fgstepQuery idx gc g p v := by
  simp only [stepWords, queryOfWords, fgstepQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AF, CW, W, V17, lo, xbit, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt; have := idx.isLt; have := gc.isLt; have := g.isLt; have := p.isLt
  rw [bit_toNat]
  simp only [toNat_zero']
  omega

/-- One STEPS iteration on a buffer in step format (`STEPS.stepCB`): the position advances by one and the
value becomes `T129` of the answer to exactly this input (`p < 255`: the position byte does not carry). -/
theorem stepCB_stepWords (H : Hash) (w0 : Word) (c p : BitVec 8) (v : BitVec 129) (hp : p.toNat < 255) :
    STEPS.stepCB H (stepWords w0 c p v) =
      stepWords w0 c (p + 1) (T129 (H (queryOfWords 0 (stepWords w0 c p v)))) := by
  simp only [STEPS.stepCB, stepWords, List.getD_cons_zero, List.getD_cons_succ]
  generalize H (queryOfWords 0 _) = a
  have hcw : CW c p + 256 = CW c (p + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [CW, BitVec.toNat_add, toNat_append_add, toNat_zero',
      show BitVec.toNat (256 : Word) = 256 from rfl, show BitVec.toNat (1 : BitVec 8) = 1 from rfl]
    have := c.isLt
    omega
  have h0 : (lo (T129 a)).extractLsb' 0 64 = a.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lo, T129, hi]
  have h1 : (lo (T129 a)).extractLsb' 64 64 = a.extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lo, T129, hi]
  have h2 : W (xbit (T129 a)) = a.extractLsb' 128 64 &&& 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
    simp only [W, BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.toNat_and, e,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hx : (xbit (T129 a)).toNat = a.toNat / 2 ^ 128 % 2 := by
      rw [xbit, T129, ← bit_toNat]; simp
    rw [hx]
    omega
  rw [hcw, h0, h1, h2]

/-! ### Seed format -/

theorem oseed_words (i : Fin LAYERS) (q : BitVec 40) (c : BitVec 8) (sk : SecretKey) :
    queryOfWords 0 [AH 1#8 i 0#8 q, CW c 0, word256 sk 0, word256 sk 1, word256 sk 2, word256 sk 3, 0, 0] =
      oseedQuery i q c sk := by
  simp only [queryOfWords, oseedQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := q.isLt; have := c.isLt; have := sk.isLt; have := i.isLt
  omega

theorem fseed_words (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c : BitVec 8) (sk : SecretKey) :
    queryOfWords 0 [AF 6#8 gc g idx, CW c 0, word256 sk 0, word256 sk 1, word256 sk 2, word256 sk 3, 0, 0] =
      fseedQuery idx gc g c sk := by
  simp only [queryOfWords, fseedQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := idx.isLt; have := gc.isLt; have := g.isLt; have := c.isLt; have := sk.isLt
  omega

/-! ### Node, digest and message formats -/

open ShrincsGolfCandidate.BigRung.Rv (lo64 hi64)

theorem onode_words (i : Fin LAYERS) (e : BitVec 8) (g : BitVec 40) (left right : BitVec 128) :
    queryOfWords 0 [AH 4#8 i e g, lo64 left, hi64 left, lo64 right, hi64 right, 0, 0, 0] =
      onodeQuery i e g left right := by
  simp only [queryOfWords, onodeQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := e.isLt; have := g.isLt; have := left.isLt; have := right.isLt; have := i.isLt
  omega

theorem fnode_words (idx : BitVec 40) (e : BitVec 4) (y : BitVec 12) (left right : BitVec 128) :
    queryOfWords 0 [AF 11#8 y e idx, lo64 left, hi64 left, lo64 right, hi64 right, 0, 0, 0] =
      fnodeQuery idx e y left right := by
  simp only [queryOfWords, fnodeQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := e.isLt; have := idx.isLt; have := y.isLt; have := left.isLt; have := right.isLt
  omega

theorem odig_words (i : Fin LAYERS) (q : BitVec 40) (ctr : BitVec 64) (m : BitVec 128) :
    queryOfWords 0 [AH 5#8 i 0#8 q, ctr, lo64 m, hi64 m, 0, 0, 0, 0] = odigQuery i q ctr m := by
  simp only [queryOfWords, odigQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := q.isLt; have := ctr.isLt; have := m.isLt; have := i.isLt
  omega

theorem mdig_words (ctr : BitVec 56) (r : BitVec 128) (msg : Message) :
    queryOfWords 0 [ctr ++ 14#8, lo64 r, hi64 r, word256 msg 0, word256 msg 1, word256 msg 2, word256 msg 3, 0] =
      mdigQuery ctr r msg := by
  simp only [queryOfWords, mdigQuery, oneBlock]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := ctr.isLt; have := r.isLt; have := msg.isLt
  omega

theorem rand_words (sk : SecretKey) (msg : Message) :
    queryOfWords 1 [13, word256 sk 0, word256 sk 1, word256 sk 2, word256 sk 3, word256 msg 0, word256 msg 1,
      word256 msg 2, word256 msg 3, 0, 0, 0, 0, 0, 0, 0] = randQuery sk msg := by
  simp only [queryOfWords, randQuery, twoBlocks]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (wordsToNat_lt _) (by simp))]
  simp only [wordsToNat, AH, AF, CW, W, layerByte, word256, toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_zero',
    ShrincsGolfCandidate.BigRung.Rv.lo64, ShrincsGolfCandidate.BigRung.Rv.hi64]
  have := sk.isLt; have := msg.isLt
  simp only [show BitVec.toNat (13 : Word) = 13 from rfl]
  omega

/-! ### Packed classes (OPK, FGRP, FPK) -/

/-- The low 128 bits of `m` values, two doublewords each, in order. -/
def loWords : (m : ℕ) → (Fin m → BitVec 129) → List Word
  | 0, _ => []
  | m + 1, v => lo64 (lo (v 0)) :: hi64 (lo (v 0)) :: loWords m (fun c => v c.succ)

theorem length_loWords (m : ℕ) (v : Fin m → BitVec 129) : (loWords m v).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [loWords, List.length_cons, ih]; ring

theorem wordsToNat_loWords (m : ℕ) (v : Fin m → BitVec 129) : wordsToNat (loWords m v) = loNat m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [loWords, wordsToNat, loNat, ih, lo64, hi64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := (lo (v 0)).isLt
    omega

theorem wordsToNat_replicate_zero (z : ℕ) : wordsToNat (List.replicate z (0 : Word)) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.replicate_succ, wordsToNat, ih]; rfl

/-- **Packed inputs**: the buffer `word, lo(v_0), ..., lo(v_{m-1}), bitmap, 0...` (`8 b` doublewords) is the
packed input `packedQuery b word (PACK v)` of `Spec.Framing`, the bitmap word holding the extra bits
(`xNat`). Instances: OPK (`b = opkBlocks`, `m = l_i`), FGRP (`b = 1`, `m = 3`), FPK (`b = 2`, `m = 7`). -/
theorem packed_words (b m z : ℕ) (w : Word) (v : Fin m → BitVec 129) (_hb : 1 ≤ b)
    (_hlen : 1 + 2 * m + 1 + z = 8 * b) (hx : xNat m v < 2 ^ 64) :
    queryOfWords (b - 1) (w :: (loWords m v ++ BitVec.ofNat 64 (xNat m v) :: List.replicate z 0)) =
      packedQuery b w (packNat m v) := by
  simp only [queryOfWords, packedQuery]
  congr 1
  congr 1
  simp only [wordsToNat, wordsToNat_append, wordsToNat_loWords, length_loWords, wordsToNat_replicate_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, packNat]
  rw [show 64 * (2 * m) = 128 * m by ring]
  ring

/-- 128-bit values, two doublewords each (the FROOT roots). -/
def nodeWords : (m : ℕ) → (Fin m → BitVec 128) → List Word
  | 0, _ => []
  | m + 1, r => lo64 (r 0) :: hi64 (r 0) :: nodeWords m (fun c => r c.succ)

theorem length_nodeWords (m : ℕ) (r : Fin m → BitVec 128) : (nodeWords m r).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [nodeWords, List.length_cons, ih]; ring

theorem wordsToNat_nodeWords (m : ℕ) (r : Fin m → BitVec 128) : wordsToNat (nodeWords m r) = catNat m r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [nodeWords, wordsToNat, catNat, ih, lo64, hi64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := (r 0).isLt
    omega

/-- **FROOT**: `AF(12,0,0,idx), root_0 .. root_3, 0...` (16 doublewords) is `frootQuery`. -/
theorem froot_words (idx : BitVec 40) (roots : Fin FOREST_TREES → BitVec 128) :
    queryOfWords 1 (AF 12#8 0#12 0#4 idx :: (nodeWords FOREST_TREES roots ++ List.replicate 7 0)) =
      frootQuery idx roots := by
  have key : wordsToNat (AF 12#8 0#12 0#4 idx :: (nodeWords FOREST_TREES roots ++ List.replicate 7 0)) =
      (AF 12#8 0#12 0#4 idx).toNat + 2 ^ 64 * catNat FOREST_TREES roots := by
    rw [wordsToNat, wordsToNat_append, wordsToNat_nodeWords, wordsToNat_replicate_zero, Nat.mul_zero,
      Nat.add_zero]
  unfold queryOfWords frootQuery packedQuery
  rw [key]
  rfl

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.ostep_words
#print axioms ShrincsGolfCandidate.BigRung.M.Lib.packed_words
#print axioms ShrincsGolfCandidate.BigRung.M.Lib.rand_words
