import ShrincsGolfCandidate.F139_2846.Requests
import ShrincsGolfCandidate.F139_2846.Simplex

/-! Exact wire regions and mixed-radix tail for the 2,846-byte signature. -/

namespace ShrincsGolfCandidate.F139_2846.WireLayout

open ShrincsGolf
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

abbrev SIG_BYTES : Nat := 2846
abbrev CHAIN_LO_BYTES : Nat := 2040
abbrev MERKLE_LO_BYTES : Nat := 540
abbrev SALT_LO_BYTES : Nat := 15
abbrev CHAIN_BIT_BYTES : Nat := 17
abbrev CARRIED_LO_BYTES : Nat := 60
abbrev TAIL_BYTES : Nat := 174
abbrev TAIL_OFFSET : Nat := 2672

theorem wire_bytes_sum :
    CHAIN_LO_BYTES + MERKLE_LO_BYTES + SALT_LO_BYTES + CHAIN_BIT_BYTES +
      CARRIED_LO_BYTES + TAIL_BYTES = SIG_BYTES := by decide

def pack139Nat (k : Nat) (f : Fin k → Fin 139) : Nat :=
  ∑ i : Fin k, (f i).val * 139 ^ i.val

theorem pack139Nat_lt (k : Nat) (f : Fin k → Fin 139) : pack139Nat k f < 139 ^ k := by
  induction k with
  | zero => simp [pack139Nat]
  | succ k ih =>
    unfold pack139Nat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    unfold pack139Nat at h1; dsimp only at h1
    have h2 : (f (Fin.last k)).val + 1 ≤ 139 := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).val + 1) * 139 ^ k ≤ 139 * 139 ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ, mul_comm (139 ^ k) 139]
    omega

theorem unpack139_pack139Nat (k : Nat) (f : Fin k → Fin 139) (j : Fin k) :
    (pack139Nat k f / 139 ^ j.val) % 139 = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold pack139Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * 139 ^ (i.val + 1)) =
        139 * pack139Nat k (fun i => f i.succ) := by
      unfold pack139Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j'
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih (fun i => f i.succ) j'

theorem pack139Nat_unpack139 (k : Nat) (x : Nat) (hx : x < 139 ^ k) :
    pack139Nat k (fun i => ⟨(x / 139 ^ i.val) % 139, Nat.mod_lt _ (by decide)⟩) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [pack139Nat]; omega
  | succ k ih =>
    unfold pack139Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / 139 < 139 ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / 139 ^ (i.val + 1)) % 139) * 139 ^ (i.val + 1)) =
        139 * pack139Nat k (fun i => ⟨((x / 139) / 139 ^ i.val) % 139, Nat.mod_lt _ (by decide)⟩) := by
      unfold pack139Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / 139) hdiv, add_comm, Nat.div_add_mod]


/-- Per-field radices in the order extracted from the tail's least significant end. -/
def tailRadices : List Nat :=
  [139 ^ 173, 2, 43886, 44908, 54093, 56611, 1758,
    26570, 25965, 21556, 20597, Simplex.simplexCard]

abbrev TAIL_LIMIT : Nat := tailRadices.prod

theorem tail_limit_lt : TAIL_LIMIT < 2 ^ (8 * TAIL_BYTES) := by decide

private def mixedPairEquiv (a b : Nat) (ha : 0 < a) : Fin a × Fin b ≃ Fin (a * b) where
  toFun x := ⟨x.1.val + a * x.2.val, by
    calc x.1.val + a * x.2.val < a + a * x.2.val :=
          Nat.add_lt_add_right x.1.isLt _
      _ = a * (x.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ x.2.isLt⟩
  invFun x := (⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨x.val / a, Nat.div_lt_of_lt_mul x.isLt⟩)
  left_inv x := by
    apply Prod.ext <;> apply Fin.ext
    · simp [Nat.mod_eq_of_lt x.1.isLt]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt x.1.isLt, Nat.zero_add]
  right_inv x := by
    apply Fin.ext
    exact Nat.mod_add_div x.val a

def TailFields : List Nat → Type
  | [] => Unit
  | a :: as => Fin a × TailFields as

private def mixedRadixEquiv (caps : List Nat) (h : ∀ a ∈ caps, 0 < a) :
    TailFields caps ≃ Fin caps.prod :=
  match caps with
  | [] =>
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun x => Fin.ext (by have := x.isLt; change _ < 1 at this; change 0 = x.val; omega) }
  | a :: as =>
    (Equiv.prodCongr (Equiv.refl (Fin a))
      (mixedRadixEquiv as (fun b hb => h b (List.mem_cons_of_mem _ hb)))).trans
      (mixedPairEquiv a as.prod (h a (List.mem_cons_self ..)))

theorem tailRadices_pos : ∀ a ∈ tailRadices, 0 < a := by
  intro a ha
  have h : List.Forall (fun n : Nat => 0 < n) tailRadices := by decide
  exact List.forall_iff_forall_mem.mp h a ha

abbrev Tail := TailFields tailRadices

def tailEquiv : Tail ≃ Fin TAIL_LIMIT :=
  mixedRadixEquiv tailRadices tailRadices_pos

def packTail (fields : Tail) : BitVec (8 * TAIL_BYTES) :=
  BitVec.ofNat _ (tailEquiv fields).val

def parseTail (bits : BitVec (8 * TAIL_BYTES)) : Option Tail :=
  if h : bits.toNat < TAIL_LIMIT then some (tailEquiv.symm ⟨bits.toNat, h⟩) else none

theorem parse_packTail (fields : Tail) : parseTail (packTail fields) = some fields := by
  have h := (tailEquiv fields).isLt
  have hbits := h.trans tail_limit_lt
  simp only [parseTail, packTail, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits, h,
    ↓reduceDIte]
  exact congrArg some (tailEquiv.symm_apply_apply fields)

theorem pack_parseTail (bits : BitVec (8 * TAIL_BYTES)) (fields : Tail)
    (h : parseTail bits = some fields) : packTail fields = bits := by
  unfold parseTail at h
  split at h
  · have hs := Option.some.inj h
    rw [← hs]
    apply BitVec.eq_of_toNat_eq
    simp only [packTail, Equiv.apply_symm_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bits.isLt]
  · contradiction

/-- Raw regions after endian decoding. The tail has its own canonicality test. -/
structure Regions where
  chainLo : BitVec (8 * CHAIN_LO_BYTES)
  merkleLo : BitVec (8 * MERKLE_LO_BYTES)
  saltLo : BitVec (8 * SALT_LO_BYTES)
  chainBit120 : BitVec (8 * CHAIN_BIT_BYTES)
  carriedLo : BitVec (8 * CARRIED_LO_BYTES)
  tail : BitVec (8 * TAIL_BYTES)

def packRegions (r : Regions) : Bytes SIG_BYTES :=
  r.tail ++ (r.carriedLo ++ (r.chainBit120 ++ (r.saltLo ++ (r.merkleLo ++ r.chainLo))))

def unpackRegions (raw : Bytes SIG_BYTES) : Regions where
  chainLo := raw.extractLsb' 0 16320
  merkleLo := raw.extractLsb' 16320 4320
  saltLo := raw.extractLsb' 20640 120
  chainBit120 := raw.extractLsb' 20760 136
  carriedLo := raw.extractLsb' 20896 480
  tail := raw.extractLsb' 21376 1392

private theorem extract_append_lo {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' 0 a = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_append_hi {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' a b = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (a + i < a) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_append_shift {a b s w : Nat} (hi : BitVec b) (lo : BitVec a) (hs : a ≤ s) :
    (hi ++ lo).extractLsb' s w = hi.extractLsb' (s - a) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (s + i < a) by omega, ↓reduceIte]
  congr 1; omega

private theorem append_extract_split (a b : Nat) (x : BitVec (b + a)) :
    x.extractLsb' a b ++ x.extractLsb' 0 a = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases ha : i < a
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - a < b by omega,
      decide_true, Bool.true_and, show a + (i - a) = i by omega]

private theorem append_extract_cat {n : Nat} (a b c : Nat) (x : BitVec n) :
    x.extractLsb' (a + b) c ++ x.extractLsb' a b = x.extractLsb' a (c + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hb : i < b
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i < c + b by omega,
      decide_true, Bool.true_and]
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - b < c by omega,
      show i < c + b by omega, decide_true, Bool.true_and, show a + b + (i - b) = a + i by omega]

private theorem extract_append_within_lo {a b s w : Nat} (hi : BitVec b) (lo : BitVec a)
    (hs : s + w ≤ a) : (hi ++ lo).extractLsb' s w = lo.extractLsb' s w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show s + i < a by omega, ↓reduceIte]

theorem unpack_packRegions (r : Regions) : unpackRegions (packRegions r) = r := by
  rcases r with ⟨chain, merkle, salt, extra, carried, tail⟩
  unfold unpackRegions packRegions
  simp only [Regions.mk.injEq]
  and_intros
  · rw [extract_append_within_lo (a := 21376) (s := 0) (w := 16320) _ _ (by decide),
      extract_append_within_lo (a := 20896) (s := 0) (w := 16320) _ _ (by decide),
      extract_append_within_lo (a := 20760) (s := 0) (w := 16320) _ _ (by decide),
      extract_append_within_lo (a := 20640) (s := 0) (w := 16320) _ _ (by decide),
      extract_append_within_lo (a := 16320) (s := 0) (w := 16320) _ _ (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · rw [extract_append_within_lo (a := 21376) (s := 16320) (w := 4320) _ _ (by decide),
      extract_append_within_lo (a := 20896) (s := 16320) (w := 4320) _ _ (by decide),
      extract_append_within_lo (a := 20760) (s := 16320) (w := 4320) _ _ (by decide),
      extract_append_within_lo (a := 20640) (s := 16320) (w := 4320) _ _ (by decide)]
    exact extract_append_hi (a := 16320) (b := 4320) _ _
  · rw [extract_append_within_lo (a := 21376) (s := 20640) (w := 120) _ _ (by decide),
      extract_append_within_lo (a := 20896) (s := 20640) (w := 120) _ _ (by decide),
      extract_append_within_lo (a := 20760) (s := 20640) (w := 120) _ _ (by decide)]
    exact extract_append_hi (a := 20640) (b := 120) _ _
  · rw [extract_append_within_lo (a := 21376) (s := 20760) (w := 136) _ _ (by decide),
      extract_append_within_lo (a := 20896) (s := 20760) (w := 136) _ _ (by decide)]
    exact extract_append_hi (a := 20760) (b := 136) _ _
  · rw [extract_append_within_lo (a := 21376) (s := 20896) (w := 480) _ _ (by decide)]
    exact extract_append_hi (a := 20896) (b := 480) _ _
  · exact extract_append_hi (a := 21376) (b := 1392) _ _

theorem pack_unpackRegions (raw : Bytes SIG_BYTES) : packRegions (unpackRegions raw) = raw := by
  unfold packRegions unpackRegions
  change raw.extractLsb' 21376 1392 ++ (raw.extractLsb' 20896 480 ++
    (raw.extractLsb' 20760 136 ++ (raw.extractLsb' 20640 120 ++
    (raw.extractLsb' 16320 4320 ++ raw.extractLsb' 0 16320)))) = raw
  rw [show _ = _ from append_extract_cat 0 16320 4320 raw,
    show _ = _ from append_extract_cat 0 20640 120 raw,
    show _ = _ from append_extract_cat 0 20760 136 raw,
    show _ = _ from append_extract_cat 0 20896 480 raw]
  exact append_extract_split 21376 1392 raw

end ShrincsGolfCandidate.F139_2846.WireLayout
