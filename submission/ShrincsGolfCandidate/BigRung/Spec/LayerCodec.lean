/-
Big rung, `big/SPEC.md` 5.3: layer codewords (exact sum, mixed radix) and `DECODE_i`.

* `decode L a`: SPEC's loop (digits of the low word for chains `0 .. s-1`, reject if anything is left, then the
  high word, reject if anything is left, reject if the digit sum is not `V`);
* `LayerAccept` (verbatim the skeleton's) and `decode_eq`: the loop accepts exactly when `LayerAccept` holds,
  and then returns the digits `layerDigit`;
* pinned bits: `layerAccept_iff_T128` (only answer bytes 0..15 matter);
* `acceptedEquiv`: accepted word pairs `(lo, hi)` are in bijection with the exact-sum codewords
  `TupleSet l w V` (`decodeWords` / `encodeWords` are inverse); `card_accepted_strings`: the number of
  accepted 128-bit strings of layer `i` is `layerCodewords i` (`Params`), via the counting DP `cntRows`.
-/
import ShrincsGolfCandidate.BigRung.Spec.Bits
import ShrincsGolfCandidate.BigRung.Spec.Tuples

namespace ShrincsGolfCandidate.BigRung.Spec

open Finset

/-! ### Counting DP: `cnt` row by row (kernel-friendly) -/

/-- Window sums of one row: with `ys = 0^w ++ old`, entry `e` of the result is
`sum_{v < w, v ≤ e} old[e - v]`, computed with the running sum `s_e = s_{e-1} + old[e] - old[e - w]`. -/
def winZip : List ℕ → List ℕ → ℕ → List ℕ
  | x :: xs, y :: ys, s => (s + x - y) :: winZip xs ys (s + x - y)
  | _, _, _ => []

/-- Rows `cnt r w e`, `e = 0 .. E`. -/
def cntRows (w E : ℕ) : ℕ → List ℕ
  | 0 => (List.range (E + 1)).map fun e => if e = 0 then 1 else 0
  | r + 1 => (fun old => winZip old (List.replicate w 0 ++ old) 0) (cntRows w E r)

/-- The window sum of `o` at `e`. -/
def winSum (w : ℕ) (o : ℕ → ℕ) (e : ℕ) : ℕ := sumTo (fun v => if v ≤ e then o (e - v) else 0) w

theorem sumTo_succ_shift (g : ℕ → ℕ) (n : ℕ) : sumTo g (n + 1) = g 0 + sumTo (fun u => g (u + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sumTo]; omega

theorem winSum_step (w : ℕ) (hw : 1 ≤ w) (o : ℕ → ℕ) (e : ℕ) :
    winSum w o (e + 1) + (if w ≤ e + 1 then o (e + 1 - w) else 0) = winSum w o e + o (e + 1) := by
  unfold winSum
  have h1 := sumTo_succ_shift (fun v => if v ≤ e + 1 then o (e + 1 - v) else 0) w
  have h2 : sumTo (fun u => if u + 1 ≤ e + 1 then o (e + 1 - (u + 1)) else 0) w =
      sumTo (fun v => if v ≤ e then o (e - v) else 0) w := by
    congr 1; funext u; simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  rw [sumTo] at h1
  simp only [Nat.zero_le, if_true, Nat.sub_zero] at h1
  rw [h2] at h1
  have h3 : (if w ≤ e + 1 then o (e + 1 - w) else 0) = (if w ≤ e + 1 then o (e + 1 - w) else 0) := rfl
  omega

theorem winSum_zero (w : ℕ) (hw : 1 ≤ w) (o : ℕ → ℕ) : winSum w o 0 = o 0 := by
  unfold winSum
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [sumTo_succ_shift]
  simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.add_one_le_iff, Nat.not_lt_zero, if_false]
  have : ∀ m, sumTo (fun _ => (0 : ℕ)) m = 0 := fun m => by induction m <;> simp_all [sumTo]
  simp [this]

/-- The lagged term `old[e - w]` (`0` for `e < w`). -/
def lagOf (w : ℕ) (o : ℕ → ℕ) (e : ℕ) : ℕ := if w ≤ e then o (e - w) else 0

theorem winZip_map (w : ℕ) (hw : 1 ≤ w) (o : ℕ → ℕ) :
    ∀ k a (Y : List ℕ), k ≤ Y.length → (∀ i, i < k → Y.getD i 0 = lagOf w o (a + i)) →
      winZip ((List.range' a k).map o) Y (if a = 0 then 0 else winSum w o (a - 1)) =
        (List.range' a k).map (winSum w o) := by
  intro k
  induction k with
  | zero => intro a Y _ _; cases Y <;> simp [winZip]
  | succ k ih =>
    intro a Y hY hlag
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, Y = y :: ys := by
      cases Y with
      | nil => simp at hY
      | cons y ys => exact ⟨y, ys, rfl⟩
    have hy : y = lagOf w o a := by simpa using hlag 0 (by omega)
    simp only [List.range'_succ, List.map_cons, winZip]
    have hval : (if a = 0 then 0 else winSum w o (a - 1)) + o a - y = winSum w o a := by
      rw [hy]
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp [winSum_zero w hw, lagOf, show ¬ w ≤ 0 by omega]
      · rw [if_neg (by omega)]
        have := winSum_step w hw o (a - 1)
        rw [show a - 1 + 1 = a by omega] at this
        simp only [lagOf] at this ⊢
        omega
    rw [hval]
    congr 1
    have := ih (a + 1) ys (by simp at hY; omega) (fun i hi => by
      have := hlag (i + 1) (by omega)
      simpa [show a + (i + 1) = a + 1 + i by omega] using this)
    simpa using this

/-- The DP computes `cnt`. -/
theorem cntRows_eq (w E : ℕ) (hw : 1 ≤ w) (r : ℕ) : cntRows w E r = (List.range (E + 1)).map (cnt r w) := by
  induction r with
  | zero => simp [cntRows, cnt]
  | succ r ih =>
    simp only [cntRows, ih]
    have := winZip_map w hw (cnt r w) (E + 1) 0 (List.replicate w 0 ++ (List.range (E + 1)).map (cnt r w))
      (by simp) (fun i hi => by
        simp only [lagOf, Nat.zero_add, List.getD_eq_getElem?_getD]
        by_cases hiw : i < w
        · rw [List.getElem?_append_left (by simpa using hiw)]; simp [hiw, show ¬ w ≤ i by omega]
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [show w ≤ i by omega, show i - w < E + 1 by omega])
    simp only [↓reduceIte, List.range_eq_range'] at this ⊢
    rw [this]
    rfl

theorem cnt_eq_cntRows (w E r e : ℕ) (hw : 1 ≤ w) (he : e ≤ E) : cnt r w e = (cntRows w E r).getD e 0 := by
  rw [cntRows_eq w E hw]; simp [List.getD_eq_getElem?_getD, show e < E + 1 by omega]

/-- Exact-sum codewords of layers 0-2 (`23` chains, radix `37`, sum `414`). -/
theorem cnt_lower : cnt lowerLayer.chains lowerLayer.radix lowerLayer.digitSum = LOWER_CODEWORDS := by
  rw [cnt_eq_cntRows _ 414 _ _ (by decide) (by decide)]; decide +kernel

/-- Exact-sum codewords of layer 3 (`24` chains, radix `31`, sum `360`). -/
theorem cnt_top : cnt topLayer.chains topLayer.radix topLayer.digitSum = TOP_CODEWORDS := by
  rw [cnt_eq_cntRows _ 360 _ _ (by decide) (by decide)]; decide +kernel

theorem cnt_layer (i : Fin LAYERS) :
    cnt (layer i).chains (layer i).radix (layer i).digitSum = layerCodewords i := by
  fin_cases i
  · exact cnt_lower
  · exact cnt_lower
  · exact cnt_lower
  · exact cnt_top

/-! ### `DECODE_i` -/

/-- `n` base-`w` digits of `x`, least significant first, and what is left (`x div w^n`). -/
def digitsOf (w : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, x => ([], x)
  | n + 1, x => let p := digitsOf w n (x / w); (x % w :: p.1, p.2)

/-- `DECODE_i(A)` (SPEC 5.3): `none` is reject. -/
def decode (L : Layer) (a : BitVec 256) : Option (List ℕ) :=
  let pl := digitsOf L.radix L.split (lowWord a)
  if pl.2 ≠ 0 then none else
  let ph := digitsOf L.radix (L.chains - L.split) (highWord a)
  if ph.2 ≠ 0 then none else
  if (pl.1 ++ ph.1).sum ≠ L.digitSum then none else some (pl.1 ++ ph.1)

/-- Digit `c` of the layer codeword (the skeleton's `layerDigit`). -/
def layerDigit (L : Layer) (a : BitVec 256) (c : ℕ) : ℕ :=
  if c < L.split then lowWord a / L.radix ^ c % L.radix
  else highWord a / L.radix ^ (c - L.split) % L.radix

/-- `DECODE_i` accepts the answer (the skeleton's `LayerAccept`). -/
def LayerAccept (L : Layer) (a : BitVec 256) : Prop :=
  lowWord a < L.radix ^ L.split ∧ highWord a < L.radix ^ (L.chains - L.split) ∧
    ∑ c ∈ Finset.range L.chains, layerDigit L a c = L.digitSum

instance (L : Layer) : DecidablePred (LayerAccept L) := fun a => by unfold LayerAccept; infer_instance

theorem digitsOf_eq (w : ℕ) (hw : 1 ≤ w) (n : ℕ) :
    ∀ x, digitsOf w n x = ((List.range n).map fun c => x / w ^ c % w, x / w ^ n) := by
  induction n with
  | zero => intro x; simp [digitsOf]
  | succ n ih =>
    intro x
    simp only [digitsOf, ih, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one,
      Prod.mk.injEq, List.cons.injEq, true_and]
    constructor
    · apply List.map_congr_left; intro c _
      simp [Function.comp, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    · rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem lt_pow_iff_div_eq_zero (x w n : ℕ) (hw : 1 ≤ w) : x / w ^ n = 0 ↔ x < w ^ n :=
  Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))

/-- The loop's digit list is the list of `layerDigit`s. -/
theorem decode_digits (L : Layer) (a : BitVec 256) :
    ((List.range L.split).map fun c => lowWord a / L.radix ^ c % L.radix) ++
      ((List.range (L.chains - L.split)).map fun c => highWord a / L.radix ^ c % L.radix) =
    (List.range (L.split + (L.chains - L.split))).map (layerDigit L a) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro c hc
    simp only [List.mem_range] at hc
    simp [layerDigit, hc]
  · apply List.map_congr_left; intro c _
    simp [layerDigit]

/-- `DECODE_i` accepts exactly when `LayerAccept` holds, and then returns the digits `layerDigit`. -/
theorem decode_eq (L : Layer) (hw : 1 ≤ L.radix) (hs : L.split ≤ L.chains) (a : BitVec 256) :
    decode L a = if LayerAccept L a then some ((List.range L.chains).map (layerDigit L a)) else none := by
  unfold decode LayerAccept
  simp only [digitsOf_eq _ hw, ne_eq, lt_pow_iff_div_eq_zero _ _ _ hw, decode_digits,
    show L.split + (L.chains - L.split) = L.chains by omega]
  have hsum : ∀ n, ((List.range n).map (layerDigit L a)).sum = ∑ c ∈ range n, layerDigit L a c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hsum]
  by_cases h1 : lowWord a < L.radix ^ L.split <;>
    by_cases h2 : highWord a < L.radix ^ (L.chains - L.split) <;>
    by_cases h3 : ∑ c ∈ range L.chains, layerDigit L a c = L.digitSum <;> simp [h1, h2, h3]

/-! ### Words, pinned bits -/

/-- Digit `c` of the word pair `(lo, hi)`. -/
def wordDigit (L : Layer) (lo hi c : ℕ) : ℕ :=
  if c < L.split then lo / L.radix ^ c % L.radix else hi / L.radix ^ (c - L.split) % L.radix

/-- `DECODE_i` accepts the word pair `(lo, hi)`. -/
def AcceptWords (L : Layer) (lo hi : ℕ) : Prop :=
  lo < L.radix ^ L.split ∧ hi < L.radix ^ (L.chains - L.split) ∧
    ∑ c ∈ Finset.range L.chains, wordDigit L lo hi c = L.digitSum

theorem layerAccept_iff_words (L : Layer) (a : BitVec 256) :
    LayerAccept L a ↔ AcceptWords L (lowWord a) (highWord a) := Iff.rfl

theorem lowWord_lt (a : BitVec 256) : lowWord a < 2 ^ 64 := bitField_lt a 0 64
theorem highWord_lt (a : BitVec 256) : highWord a < 2 ^ 64 := bitField_lt a 64 64

/-- Only the 128 bits `T128 a` (answer bytes 0..15) are tested. -/
theorem layerAccept_iff_T128 (L : Layer) (a : BitVec 256) :
    LayerAccept L a ↔ AcceptWords L ((T128 a).toNat % 2 ^ 64) ((T128 a).toNat / 2 ^ 64) := by
  rw [T128_words, add_two_pow_mul_mod _ (lowWord_lt a), add_two_pow_mul_div _ (lowWord_lt a)]
  rfl

/-! ### Accepted word pairs and exact-sum codewords -/

/-- The digits of an accepted pair, as a tuple. -/
def decodeWords (L : Layer) (lo hi : ℕ) : Fin L.chains → ℕ := fun c => wordDigit L lo hi c

/-- Extension of a tuple by zero. -/
def extTuple {n : ℕ} (x : Fin n → ℕ) (c : ℕ) : ℕ := if h : c < n then x ⟨c, h⟩ else 0

/-- The word pair of a digit tuple: chains `0 .. s-1` in the low word, the others in the high word,
least significant first (inverse of `decodeWords`). -/
def encodeWords (L : Layer) (x : Fin L.chains → ℕ) : ℕ × ℕ :=
  (∑ c : Fin L.split, extTuple x c * L.radix ^ (c : ℕ),
    ∑ c : Fin (L.chains - L.split), extTuple x (L.split + c) * L.radix ^ (c : ℕ))

/-- Base-`r` digits of a number below `r^n` recompose it. -/
theorem sum_digits (r n x : ℕ) (hx : x < r ^ n) : ∑ c : Fin n, x / r ^ (c : ℕ) % r * r ^ (c : ℕ) = x := by
  have := congr_arg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨x, hx⟩ : Fin (r ^ n)))
  rw [finFunctionFinEquiv_apply] at this
  simpa [finFunctionFinEquiv_symm_apply_val] using this

/-- Digits of a recomposed tuple. -/
theorem digits_sum (r n : ℕ) (f : Fin n → ℕ) (hf : ∀ c, f c < r) :
    (∑ c : Fin n, f c * r ^ (c : ℕ)) < r ^ n ∧
      ∀ i : Fin n, (∑ c : Fin n, f c * r ^ (c : ℕ)) / r ^ (i : ℕ) % r = f i := by
  let F : Fin n → Fin r := fun c => ⟨f c, hf c⟩
  have hv : (finFunctionFinEquiv F : ℕ) = ∑ c : Fin n, f c * r ^ (c : ℕ) := by
    rw [finFunctionFinEquiv_apply]
  refine ⟨hv ▸ (finFunctionFinEquiv F).isLt, fun i => ?_⟩
  have := congr_arg (fun g => ((g i : Fin r) : ℕ)) (finFunctionFinEquiv.symm_apply_apply F)
  simp only [finFunctionFinEquiv_symm_apply_val, hv, F] at this
  exact this

theorem decodeWords_spec (L : Layer) (hw : 1 ≤ L.radix) (hs : L.split ≤ L.chains) (lo hi : ℕ)
    (h : AcceptWords L lo hi) :
    TupleValid L.chains L.radix L.digitSum (decodeWords L lo hi) ∧
      encodeWords L (decodeWords L lo hi) = (lo, hi) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun c => ?_, ?_⟩, ?_⟩
  · simp only [decodeWords, wordDigit]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  · rw [← h3, ← Fin.sum_univ_eq_sum_range]; rfl
  · simp only [encodeWords, Prod.mk.injEq]
    constructor
    · conv_rhs => rw [← sum_digits L.radix L.split lo h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : (c : ℕ) < L.chains := by omega
      simp [extTuple, hc, decodeWords, wordDigit, c.isLt]
    · conv_rhs => rw [← sum_digits L.radix (L.chains - L.split) hi h2]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : L.split + (c : ℕ) < L.chains := by omega
      simp [extTuple, hc, decodeWords, wordDigit]

theorem encodeWords_spec (L : Layer) (hs : L.split ≤ L.chains) (x : Fin L.chains → ℕ)
    (h : TupleValid L.chains L.radix L.digitSum x) :
    AcceptWords L (encodeWords L x).1 (encodeWords L x).2 ∧ decodeWords L (encodeWords L x).1 (encodeWords L x).2 = x := by
  obtain ⟨hx, hsum⟩ := h
  have hlo := digits_sum L.radix L.split (fun c : Fin L.split => extTuple x c) (fun c => by
    simp only [extTuple]; split_ifs
    · exact hx _
    · omega)
  have hhi := digits_sum L.radix (L.chains - L.split) (fun c => extTuple x (L.split + c)) (fun c => by
    simp only [extTuple]; split_ifs
    · exact hx _
    · omega)
  have hdig : decodeWords L (encodeWords L x).1 (encodeWords L x).2 = x := by
    funext c
    simp only [decodeWords, wordDigit, encodeWords]
    split_ifs with hc
    · have := hlo.2 ⟨c, hc⟩
      simp only at this
      rw [this]; simp [extTuple, c.isLt]
    · have := hhi.2 ⟨c - L.split, by omega⟩
      simp only at this
      rw [this]; simp only [extTuple]
      rw [dif_pos (by omega)]
      congr 1; apply Fin.ext; simp only; omega
  refine ⟨⟨hlo.1, hhi.1, ?_⟩, hdig⟩
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun c _ => congr_fun hdig c

/-- Accepted word pairs are in bijection with the exact-sum codewords of the layer. -/
def acceptedEquiv (L : Layer) (hw : 1 ≤ L.radix) (hs : L.split ≤ L.chains) :
    {p : ℕ × ℕ // AcceptWords L p.1 p.2} ≃ TupleSet L.chains L.radix L.digitSum where
  toFun p := ⟨fun c => ⟨decodeWords L p.1.1 p.1.2 c, (decodeWords_spec L hw hs _ _ p.2).1.1 c⟩,
    (decodeWords_spec L hw hs _ _ p.2).1.2⟩
  invFun t := ⟨encodeWords L (fun c => t.1 c), (encodeWords_spec L hs _ ⟨fun c => (t.1 c).isLt, t.2⟩).1⟩
  left_inv p := by
    apply Subtype.ext
    simp only
    exact (decodeWords_spec L hw hs _ _ p.2).2
  right_inv t := by
    apply Subtype.ext; funext c; apply Fin.ext
    simp only
    exact congr_fun (encodeWords_spec L hs _ ⟨fun c => (t.1 c).isLt, t.2⟩).2 c

/-- The accepted digit vector of an accepted pair determines the pair: two accepted pairs with the same
digits are equal. -/
theorem decodeWords_injective (L : Layer) (hw : 1 ≤ L.radix) (hs : L.split ≤ L.chains) {lo hi lo' hi' : ℕ}
    (h : AcceptWords L lo hi) (h' : AcceptWords L lo' hi') (he : decodeWords L lo hi = decodeWords L lo' hi') :
    lo = lo' ∧ hi = hi' := by
  have := (decodeWords_spec L hw hs _ _ h).2
  rw [he, (decodeWords_spec L hw hs _ _ h').2] at this
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem layer_radix_pos (i : Fin LAYERS) : 1 ≤ (layer i).radix := by fin_cases i <;> decide
theorem layer_split_le (i : Fin LAYERS) : (layer i).split ≤ (layer i).chains := by fin_cases i <;> decide

/-- The number of accepted word pairs of layer `i` is its number of exact-sum codewords. -/
theorem card_accepted_words (i : Fin LAYERS) :
    Nat.card {p : ℕ × ℕ // AcceptWords (layer i) p.1 p.2} = layerCodewords i := by
  rw [Nat.card_congr (acceptedEquiv _ (layer_radix_pos i) (layer_split_le i)), Nat.card_eq_fintype_card,
    card_tupleSet, cnt_layer]

/-- Accepted 128-bit strings `t` (`lo = t mod 2^64`, `hi = t div 2^64`) and accepted pairs. -/
def acceptedStringEquiv (i : Fin LAYERS) :
    {t : BitVec 128 // AcceptWords (layer i) (t.toNat % 2 ^ 64) (t.toNat / 2 ^ 64)} ≃
      {p : ℕ × ℕ // AcceptWords (layer i) p.1 p.2} where
  toFun t := ⟨(t.1.toNat % 2 ^ 64, t.1.toNat / 2 ^ 64), t.2⟩
  invFun p := ⟨BitVec.ofNat 128 (p.1.1 + 2 ^ 64 * p.1.2), by
    have hb := radix_products_fit i
    have h1 : p.1.1 < 2 ^ 64 := lt_of_lt_of_le p.2.1 hb.1
    have h2 : p.1.2 < 2 ^ 64 := lt_of_lt_of_le p.2.2.1 hb.2
    rw [toNat_ofNat_of_lt (add_two_pow_mul_lt h1 h2), add_two_pow_mul_mod _ h1, add_two_pow_mul_div _ h1]
    exact p.2⟩
  left_inv t := by
    apply Subtype.ext
    apply BitVec.eq_of_toNat_eq
    simp only
    rw [toNat_ofNat_of_lt (by have := t.1.isLt; omega), Nat.mod_add_div]
  right_inv p := by
    have hb := radix_products_fit i
    have h1 : p.1.1 < 2 ^ 64 := lt_of_lt_of_le p.2.1 hb.1
    have h2 : p.1.2 < 2 ^ 64 := lt_of_lt_of_le p.2.2.1 hb.2
    apply Subtype.ext
    simp only
    rw [toNat_ofNat_of_lt (add_two_pow_mul_lt h1 h2), add_two_pow_mul_mod _ h1, add_two_pow_mul_div _ h1]

/-- Layer `i` accepts exactly `layerCodewords i` of the `2^128` values of the pinned bits. -/
theorem card_accepted_strings (i : Fin LAYERS) :
    Nat.card {t : BitVec 128 // AcceptWords (layer i) (t.toNat % 2 ^ 64) (t.toNat / 2 ^ 64)} =
      layerCodewords i := by
  rw [Nat.card_congr (acceptedStringEquiv i), card_accepted_words]

/-- An answer is the pair (pinned bits `T128`, the other 128 bits). -/
def answerSplit (a : BitVec 256) : BitVec 128 × BitVec 128 := (T128 a, a.extractLsb' 128 128)

theorem answerSplit_bijective : Function.Bijective answerSplit := by
  refine (Function.bijective_iff_has_inverse).2 ⟨fun p => p.2 ++ p.1, ?_, ?_⟩
  · intro a
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [answerSplit, T128, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs with h
    · rw [decide_eq_true h, Bool.true_and, Nat.zero_add]
    · rw [decide_eq_true (by omega : j - 128 < 128), Bool.true_and, show 128 + (j - 128) = j by omega]
  · intro p
    simp only [answerSplit, T128]
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hj]
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hj]

/-- Layer `i` accepts exactly `layerCodewords i * 2^128` of the `2^256` answers, i.e. one uniform answer is
accepted with probability `layerCodewords i / 2^128`. -/
theorem card_accepted_answers (i : Fin LAYERS) :
    Nat.card {a : BitVec 256 // LayerAccept (layer i) a} = layerCodewords i * 2 ^ 128 := by
  let e : {a : BitVec 256 // LayerAccept (layer i) a} ≃
      {t : BitVec 128 // AcceptWords (layer i) (t.toNat % 2 ^ 64) (t.toNat / 2 ^ 64)} × BitVec 128 :=
    { toFun := fun a => (⟨T128 a.1, (layerAccept_iff_T128 _ _).1 a.2⟩, a.1.extractLsb' 128 128)
      invFun := fun p => ⟨(Equiv.ofBijective _ answerSplit_bijective).symm (p.1.1, p.2), by
        rw [layerAccept_iff_T128]
        have := congr_arg Prod.fst
          ((Equiv.ofBijective _ answerSplit_bijective).apply_symm_apply (p.1.1, p.2))
        simp only [Equiv.ofBijective_apply, answerSplit] at this
        rw [this]; exact p.1.2⟩
      left_inv := fun a => by
        apply Subtype.ext
        exact (Equiv.ofBijective _ answerSplit_bijective).symm_apply_apply a.1
      right_inv := fun p => by
        have := (Equiv.ofBijective _ answerSplit_bijective).apply_symm_apply (p.1.1, p.2)
        simp only [Equiv.ofBijective_apply, answerSplit, Prod.mk.injEq] at this
        ext1
        · exact Subtype.ext this.1
        · exact this.2 }
  rw [Nat.card_congr e, Nat.card_prod, card_accepted_strings, Nat.card_eq_fintype_card, Fintype.card_bitVec]

/-! ### Behaviour check against the reference (`codec.decode_digits` of `big/ref`, random answers) -/

section Vectors

example : decode lowerLayer 72651803759443294369999944137997843937825671821658515372099587803412169184928 =
    some [36, 36, 32, 3, 4, 34, 6, 23, 3, 32, 13, 2, 5, 27, 26, 4, 15, 5, 35, 27, 3, 36, 7] := by decide
example : decode lowerLayer 72651803759443294369999944137997843937825671821658515372099587803412169184929 =
    none := by decide
example : decode topLayer 21753978529593777596570806144882710155547253227973497281844989717400649693519 =
    some [30, 30, 30, 30, 26, 12, 1, 7, 1, 17, 27, 4, 9, 13, 4, 17, 3, 18, 9, 17, 26, 21, 5, 3] := by decide
example : decode topLayer 21753978529593777596570806144882710155547253227973497281844989717400649693518 =
    none := by decide

end Vectors

end ShrincsGolfCandidate.BigRung.Spec
