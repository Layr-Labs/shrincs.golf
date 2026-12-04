/-
M.Ver.VLAYEROpk (VERIFY-M). The OPK buffer after the chain loop, read by HN, is SPEC-B's
`packQuery (wordAH 3 i 0 q) ends`: word, the low parts of the chain ends, the bitmap word, zero padding.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERPre

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (read128 lo64 hi64 DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

theorem readWords_succ (s : MachineState) (base : Word) (n : ℕ) :
    s.readWords base (n + 1) = s.getMem base :: s.readWords (base + 8) n := rfl

theorem readWords_add (s : MachineState) : ∀ (m n : ℕ) (base : Word),
    s.readWords base (m + n) = s.readWords base m ++ s.readWords (base + BitVec.ofNat 64 (8 * m)) n
  | 0, n, base => by simp [MachineState.readWords]
  | m + 1, n, base => by
    rw [show m + 1 + n = (m + n) + 1 by omega, readWords_succ, readWords_succ, readWords_add s m n,
      List.cons_append]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; ring

theorem readWords_zero (s : MachineState) : ∀ (n : ℕ) (base : Word),
    (∀ j < n, s.getMem (base + BitVec.ofNat 64 (8 * j)) = 0) → s.readWords base n = List.replicate n 0
  | 0, _, _ => rfl
  | n + 1, base, h => by
    rw [readWords_succ, List.replicate_succ, readWords_zero s n (base + 8) (fun j hj => by
      have := h (j + 1) (by omega)
      rw [show base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) by
        rw [BitVec.add_assoc]; congr 1
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; ring]
      exact this)]
    congr 1
    have := h 0 (by omega); simpa using this

/-- Two doublewords per value, read back as `loWords`. -/
theorem readWords_lo (s : MachineState) : ∀ (m : ℕ) (v : Fin m → BitVec 129) (base : Word),
    (∀ k : Fin m, s.getMem (base + BitVec.ofNat 64 (16 * k)) = lo64 (Spec.lo (v k)) ∧
      s.getMem (base + BitVec.ofNat 64 (16 * k + 8)) = hi64 (Spec.lo (v k))) →
    s.readWords base (2 * m) = Lib.loWords m v
  | 0, _, _, _ => rfl
  | m + 1, v, base, h => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, readWords_succ, readWords_succ, Lib.loWords]
    have h0 := h 0
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] at h0
    rw [show base + BitVec.ofNat 64 0 = base by simp] at h0
    rw [h0.1, show base + 8 = base + BitVec.ofNat 64 8 from rfl, h0.2]
    congr 2
    apply readWords_lo s m (fun c => v c.succ) (base + 8 + 8)
    intro k
    have hk := h k.succ
    simp only [Fin.val_succ] at hk
    have e1 : base + 8 + 8 + BitVec.ofNat 64 (16 * k) = base + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; ring
    have e2 : base + 8 + 8 + BitVec.ofNat 64 (16 * k + 8) = base + BitVec.ofNat 64 (16 * (k + 1) + 8) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; ring
    rw [e1, e2]; exact hk

theorem xNat_eq : ∀ (m : ℕ) (v : Fin m → BitVec 129),
    Spec.xNat m v = ∑ j : Fin m, (Spec.xbit (v j)).toNat * 2 ^ (j : ℕ)
  | 0, _ => rfl
  | m + 1, v => by
    rw [Spec.xNat, xNat_eq m, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem map_range_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun j : Fin n => f j) := by
  apply List.ext_getElem <;> simp


theorem sum_bits_lt (e : ℕ → BitVec 129) : ∀ n,
    ∑ j ∈ Finset.range n, (Spec.xbit (e j)).toNat * 2 ^ j < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : (Spec.xbit (e n)).toNat ≤ 1 := by cases Spec.xbit _ <;> simp
    have h2 := sum_bits_lt e n
    have h3 := Nat.mul_le_mul_right (2 ^ n) h1
    omega

theorem xNat_fun (n : ℕ) (e : ℕ → BitVec 129) :
    Spec.xNat n (fun j : Fin n => e j) = ∑ j ∈ Finset.range n, (Spec.xbit (e j)).toNat * 2 ^ j := by
  rw [xNat_eq, Fin.sum_univ_eq_sum_range (fun j => (Spec.xbit (e j)).toNat * 2 ^ j)]

/-- **OPK** from the buffer: word, the `l` low parts, the bitmap, zero padding. -/
theorem opk_query (i : Fin LAYERS) (q : ℕ) (hq : q < 2 ^ 39) (e : ℕ → BitVec 129) (v : MachineState)
    (hw : v.getMem 832 = BinOp.eval .or (s4 i q) 3)
    (hsl : ∀ j < (layer i).chains, v.getMem (BitVec.ofNat 64 (840 + 16 * j)) = lo64 (Spec.lo (e j)) ∧
      v.getMem (BitVec.ofNat 64 (848 + 16 * j)) = hi64 (Spec.lo (e j)))
    (hbm : v.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) =
      BitVec.ofNat 64 (∑ j ∈ Finset.range (layer i).chains, (Spec.xbit (e j)).toNat * 2 ^ j))
    (hz : ∀ k, 848 + 16 * (layer i).chains + 8 * k < 832 + 64 * Spec.opkBlocks (layer i) →
      v.getMem (BitVec.ofNat 64 (848 + 16 * (layer i).chains + 8 * k)) = 0) :
    queryOfWords (Spec.opkBlocks (layer i) - 1) (v.readWords 832 (8 * Spec.opkBlocks (layer i))) =
      Spec.packQuery (Spec.wordAH 3 i 0 q) ((List.range (layer i).chains).map e) := by
  obtain ⟨-, -, -, -, hl1, hl24, -, -, -, -, -, -, -, -, -, -, -, hop1, hop2, hop3, hop4⟩ := consts i
  set l := (layer i).chains with hl
  set b := Spec.opkBlocks (layer i) with hb
  have hbl : 2 * l + 2 ≤ 8 * b := by have := hop2; rw [hop1] at this; omega
  set z := 8 * b - 2 * l - 2 with hzdef
  set ev : Fin l → BitVec 129 := fun j => e j with hev
  have hx : Spec.xNat l ev < 2 ^ 64 := by
    rw [hev, xNat_fun]
    have := sum_bits_lt e l
    have : 2 ^ l ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hl24
    omega
  -- the buffer as a list
  have hlist : v.readWords 832 (8 * b) =
      BinOp.eval .or (s4 i q) 3 :: (Lib.loWords l ev ++ BitVec.ofNat 64 (Spec.xNat l ev) :: List.replicate z 0) := by
    rw [show 8 * b = 1 + (2 * l + (1 + z)) by omega, readWords_add, readWords_add, readWords_add]
    simp only [MachineState.readWords, hw, List.singleton_append, List.cons_append, List.nil_append]
    congr 1
    congr 1
    · apply readWords_lo v l ev
      intro k
      have := hsl k k.isLt
      have e1 : (832 : Word) + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (16 * k) = BitVec.ofNat 64 (840 + 16 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (832 : Word) = BitVec.ofNat 64 832 from rfl, ← BitVec.ofNat_add]
        congr 1; ring
      have e2 : (832 : Word) + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (16 * k + 8) =
          BitVec.ofNat 64 (848 + 16 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (832 : Word) = BitVec.ofNat 64 832 from rfl, ← BitVec.ofNat_add]
        congr 1; ring
      rw [e1, e2]; exact this
    · have e3 : (832 : Word) + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (8 * (2 * l)) =
          BitVec.ofNat 64 (840 + 16 * l) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (832 : Word) = BitVec.ofNat 64 832 from rfl, ← BitVec.ofNat_add]
        congr 1; ring
      rw [e3, hbm, hev, xNat_fun]
      congr 1
      apply readWords_zero
      intro k hk
      have := hz k (by rw [hop1] at hop2; omega)
      rw [show BitVec.ofNat 64 (840 + 16 * l) + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (8 * k) =
        BitVec.ofNat 64 (848 + 16 * l + 8 * k) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; ring]
      exact this
  have hpk := Lib.packed_words b l z (BinOp.eval .or (s4 i q) 3) ev hop4 (by omega) hx
  rw [hlist, show b - 1 = b - 1 from rfl, hpk, map_range_ofFn]
  have hw3 : BinOp.eval .or (s4 i q) 3 = Spec.AH 3#8 i 0#8 (BitVec.ofNat 40 q) := by
    apply BitVec.eq_of_toNat_eq
    have := ah_word i q 3 i.isLt hq (by norm_num)
    rw [show BinOp.eval .or (s4 i q) 3 = BinOp.eval .or (s4 i q) (BitVec.ofNat 64 3) from rfl]
    simp only [s4] at *
    rw [this, Spec.wordAH_toNat 3 i 0 q (by norm_num) (by norm_num) (by omega)]
  rw [Spec.opk_bridge i q (by omega) ev, hw3]
  rfl

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
