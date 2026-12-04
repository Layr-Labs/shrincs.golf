/-
M.Tree.OtsKeyWords (KEYGEN-M). Word-level facts behind OTSKEY, REDUCE and STREE, stated against SPEC-B's
functional programs directly (`Spec.walk`, `Spec.stepQuery`, `Spec.seedQuery`, `Spec.packQuery`,
`Spec.nodeQuery`): the contract's `queryOfWords 0 ws` is `Spec.leQuery 0 (wordsToNat ws)` by definition,
so a buffer whose words have the right `toNat` IS the Spec input.

* `stepW w0 c p v`: the chain buffer in step format with a numeric position (`CW(c,p) = c + 256 p`);
  `walk_stepW`: `n` STEPS iterations on it are `Spec.walk` (value and inputs), for `p + n ≤ 255`;
* `or_toNat`: an OR of disjoint fields is their sum (the node / address words of the code);
* `pbWords`: the OPK buffer from the chain ends (`opk_query`: it is `Spec.packQuery`).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Frames
import ShrincsGolfCandidate.BigRung.Spec.Program

namespace ShrincsGolfCandidate.BigRung.M.Tree

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.M.Lib (W stepWords stepCB_stepWords)
open ShrincsGolfCandidate.BigRung.Rv (lo64 hi64)

set_option exponentiation.threshold 1200

/-! ### Disjoint ORs -/

/-- An OR of a word whose low `k` bits are zero with a word below `2^k` is their sum. -/
theorem or_toNat (x y : Word) (k : ℕ) (hx : x.toNat % 2 ^ k = 0) (hy : y.toNat < 2 ^ k) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨m, hm⟩ : ∃ m, x.toNat = 2 ^ k * m := ⟨x.toNat / 2 ^ k, by
    have := Nat.div_add_mod x.toNat (2 ^ k); omega⟩
  rw [hm, ← Nat.two_pow_add_eq_or_of_lt hy]

theorem shl_toNat (x : Word) (k : ℕ) (h : x.toNat * 2 ^ k < 2 ^ 64) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem toNat_ofNat_lt {x : ℕ} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem eq_ofNat_of_toNat {x : Word} {n : ℕ} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt)]

/-- The hypertree address word as the code forms it: `(i << 8 | q << 24) | tag`. -/
theorem ah_word (i q tag : ℕ) (hi : i < 2 ^ 8) (hq : q < 2 ^ 40) (ht : tag < 2 ^ 8) :
    (((BitVec.ofNat 64 i <<< 8) ||| (BitVec.ofNat 64 q <<< 24)) ||| BitVec.ofNat 64 tag).toNat =
      wordAH tag i 0 q := by
  have e1 : (BitVec.ofNat 64 i <<< 8).toNat = i * 2 ^ 8 := by
    rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have e2 : (BitVec.ofNat 64 q <<< 24).toNat = q * 2 ^ 24 := by
    rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have e3 : ((BitVec.ofNat 64 i <<< 8) ||| (BitVec.ofNat 64 q <<< 24)).toNat = i * 2 ^ 8 + q * 2 ^ 24 := by
    rw [Nat.add_comm, ← e1, ← e2, ← or_toNat _ _ 24 (by rw [e2]; simp) (by rw [e1]; omega),
      BitVec.or_comm]
  rw [or_toNat _ _ 8 (by rw [e3]; omega) (by rw [toNat_ofNat_lt (by omega)]; exact ht), e3,
    toNat_ofNat_lt (by omega)]
  unfold wordAH; ring

/-! ### Step format with a numeric position -/

/-- The chain buffer in step format: `w0, CW(c,p), lo(v), W(x(v)), 0, 0, 0`. -/
def stepW (w0 : Word) (c p : ℕ) (v : BitVec 129) : List Word :=
  [w0, BitVec.ofNat 64 (wordCW c p), lo64 (lo v), hi64 (lo v), W (xbit v), 0, 0, 0]

theorem stepW_eq (w0 : Word) (c p : ℕ) (v : BitVec 129) (hc : c < 256) (hp : p < 256) :
    stepW w0 c p v = stepWords w0 (BitVec.ofNat 8 c) (BitVec.ofNat 8 p) v := by
  unfold stepW stepWords
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [CW, BitVec.toNat_ofNat, ShrincsGolfCandidate.BigRung.M.Lib.toNat_append_add, wordCW]
  have : (0 : BitVec 48).toNat = 0 := rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordsToNat_stepW (w0 : Word) (c p : ℕ) (v : BitVec 129) (hc : c < 256) (hp : p < 256) :
    wordsToNat (stepW w0 c p v) = w0.toNat + 2 ^ 64 * wordCW c p + 2 ^ 128 * v.toNat := by
  simp only [stepW, wordsToNat, lo64, hi64, W, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl]
  have hl : (lo v).toNat = v.toNat % 2 ^ 128 := by
    simp [lo, BitVec.extractLsb'_toNat]
  have hx : (xbit v).toNat = v.toNat / 2 ^ 128 := by
    rw [xbit, ShrincsGolfCandidate.BigRung.M.Lib.bit_toNat]; have := v.isLt; omega
  rw [hl, hx]
  have := v.isLt
  have : wordCW c p < 2 ^ 64 := by unfold wordCW; omega
  omega

/-- The step-format buffer read as an input is `Spec.stepQuery`. -/
theorem query_stepW (w0 : Word) (c p : ℕ) (v : BitVec 129) (hc : c < 256) (hp : p < 256) :
    queryOfWords 0 (stepW w0 c p v) = stepQuery w0.toNat c p v := by
  unfold stepQuery leQuery queryOfWords
  rw [wordsToNat_stepW _ _ _ _ hc hp]

theorem stepCB_stepW (H : Hash) (w0 : Word) (c p : ℕ) (v : BitVec 129) (hc : c < 256) (hp : p < 255) :
    M.Lib.STEPS.stepCB H (stepW w0 c p v) = stepW w0 c (p + 1) (T129 (H (stepQuery w0.toNat c p v))) := by
  rw [stepW_eq _ _ _ _ hc (by omega), stepCB_stepWords H _ _ _ _ (by rw [BitVec.toNat_ofNat]; omega),
    ← stepW_eq _ _ _ _ hc (by omega), query_stepW _ _ _ _ hc (by omega), stepW_eq _ _ _ _ hc (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 8).toNat = 1 from rfl]
  omega

/-- **`n` STEPS iterations are `Spec.walk`**, value and inputs, while the position stays below 256. -/
theorem walk_stepW (H : Hash) (w0 : Word) (c : ℕ) (hc : c < 256) :
    ∀ (n p : ℕ) (v : BitVec 129), p + n ≤ 255 →
      (M.Lib.STEPS.stepCB H)^[n] (stepW w0 c p v) = stepW w0 c (p + n) (eval H (walk w0.toNat c p v n)) ∧
      M.Lib.STEPS.stepInputs H (stepW w0 c p v) n = qtrace H (walk w0.toNat c p v n) := by
  intro n
  induction n with
  | zero => intro p v _; simp [walk, M.Lib.STEPS.stepInputs]
  | succ n ih =>
    intro p v hpn
    have h1 := stepCB_stepW H w0 c p v hc (by omega)
    obtain ⟨ih1, ih2⟩ := ih (p + 1) (T129 (H (stepQuery w0.toNat c p v))) (by omega)
    have hw : walk w0.toNat c p v (n + 1) =
        ask (stepQuery w0.toNat c p v) >>= fun a => walk w0.toNat c (p + 1) (T129 a) n := by
      simp only [walk]
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1, ih1, hw, eval_ask_bind, show p + 1 + n = p + (n + 1) by omega]
    · rw [hw, qtrace_ask_bind, ← ih2]
      simp only [M.Lib.STEPS.stepInputs]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
      · simp only [Function.iterate_zero, id]; exact query_stepW _ _ _ _ hc (by omega)
      · refine List.map_congr_left (fun j _ => ?_)
        simp only [Function.comp, Function.iterate_succ_apply, h1]

/-- After HC, the value field is `T129` of the answer: the buffer with the seed answer and the position
field `c` is `stepW w0 c 0 (T129 a)`. -/
theorem stepW_T129 (w0 : Word) (c : ℕ) (a : BitVec 256) :
    stepW w0 c 0 (T129 a) = [w0, BitVec.ofNat 64 c, a.extractLsb' 0 64, a.extractLsb' 64 64,
      a.extractLsb' 128 64 &&& 1#64, 0, 0, 0] := by
  have h0 : lo64 (lo (T129 a)) = a.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lo64, lo, T129, hi]
  have h1 : hi64 (lo (T129 a)) = a.extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi64, lo, T129, hi]
  have h2 : W (xbit (T129 a)) = a.extractLsb' 128 64 &&& 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
    simp only [W, BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.toNat_and, e,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hx : (xbit (T129 a)).toNat = a.toNat / 2 ^ 128 % 2 := by
      rw [xbit, T129, ← ShrincsGolfCandidate.BigRung.M.Lib.bit_toNat]; simp
    rw [hx]
    omega
  simp only [stepW, wordCW, Nat.mul_zero, Nat.add_zero, h0, h1, h2]

/-! ### Seed format -/

/-- The secret key as the four doublewords at SK read it. -/
def skOf (s : MachineState) : SecretKey :=
  BitVec.ofNat 256 (wordsToNat [s.getMem 0x20, s.getMem 0x28, s.getMem 0x30, s.getMem 0x38])

theorem query_seed (s : MachineState) (w0 : Word) (c : ℕ) (hc : c < 2 ^ 64) :
    queryOfWords 0 [w0, BitVec.ofNat 64 c, s.getMem 0x20, s.getMem 0x28, s.getMem 0x30, s.getMem 0x38, 0, 0] =
      seedQuery w0.toNat c (skOf s) := by
  unfold seedQuery leQuery queryOfWords skOf
  congr 2
  have h1 := (s.getMem 0x20).isLt; have h2 := (s.getMem 0x28).isLt
  have h3 := (s.getMem 0x30).isLt; have h4 := (s.getMem 0x38).isLt
  simp only [wordsToNat, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  ring

/-! ### Packed format (OPK) -/

/-- The low parts of values, two doublewords each. -/
def loWs : List (BitVec 129) → List Word
  | [] => []
  | v :: vs => lo64 (lo v) :: hi64 (lo v) :: loWs vs

theorem loWs_length (vs : List (BitVec 129)) : (loWs vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [loWs, List.length_cons, ih]; ring

theorem wordsToNat_loWs (vs : List (BitVec 129)) : wordsToNat (loWs vs) = lowsNat vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [loWs, wordsToNat, lowsNat, ih, lo64, hi64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hl : (lo v).toNat = v.toNat % 2 ^ 128 := by simp [lo, BitVec.extractLsb'_toNat]
    rw [hl]
    omega

theorem bitsNat_lt (vs : List (BitVec 129)) : bitsNat vs < 2 ^ vs.length := by
  induction vs with
  | nil => simp [bitsNat]
  | cons v vs ih =>
    simp only [bitsNat, List.length_cons, pow_succ]
    have := v.isLt
    have : v.toNat / 2 ^ 128 < 2 := by omega
    omega

theorem bitsNat_append (vs : List (BitVec 129)) (v : BitVec 129) :
    bitsNat (vs ++ [v]) = bitsNat vs + 2 ^ vs.length * (v.toNat / 2 ^ 128) := by
  induction vs with
  | nil => simp [bitsNat]
  | cons u us ih => simp only [List.cons_append, bitsNat, ih, List.length_cons, pow_succ]; ring

theorem lowsNat_append (vs : List (BitVec 129)) (v : BitVec 129) :
    lowsNat (vs ++ [v]) = lowsNat vs + 2 ^ (128 * vs.length) * (v.toNat % 2 ^ 128) := by
  induction vs with
  | nil => simp [lowsNat]
  | cons u us ih =>
    simp only [List.cons_append, lowsNat, ih, List.length_cons, Nat.mul_succ, pow_add]; ring

/-- The OPK buffer: word, low parts, bitmap, zeros. -/
theorem opk_query (w : Word) (vs : List (BitVec 129)) (bm : Word) (hbm : bm.toNat = bitsNat vs) (z n : ℕ)
    (hn : n = blocksFor (8 + 16 * vs.length + (vs.length + 7) / 8) - 1) :
    queryOfWords n (w :: (loWs vs ++ bm :: List.replicate z 0)) = packQuery w.toNat vs := by
  unfold packQuery leQuery queryOfWords
  rw [hn]
  congr 2
  simp only [wordsToNat, ShrincsGolfCandidate.BigRung.M.Lib.wordsToNat_append, wordsToNat_loWs, loWs_length,
    ShrincsGolfCandidate.BigRung.M.Lib.wordsToNat_replicate_zero, hbm, packListNat]
  rw [show 64 * (2 * vs.length) = 128 * vs.length by ring]
  ring

end ShrincsGolfCandidate.BigRung.M.Tree
