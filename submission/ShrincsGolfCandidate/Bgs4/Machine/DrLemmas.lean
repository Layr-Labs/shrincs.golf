import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Direct-rank decoder support lemmas (`DrLemmas.lean`, M1MAX directrank-machine)

1. Data-blob dword reads under `SelTableAt` (constant block and count-table rows, as the same row literals the
   spec's `wotsCnt` reads).
2. Multi-limb arithmetic for `dr_full`'s 3-limb restoring division and 2-limb rank scan.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.DrLemmas

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### 1. Byte views of the data blob -/

theorem natLEBytes_getD (n len j : Nat) (hj : j < len) :
    (DrData.natLEBytes n len).getD j 0#8 = BitVec.ofNat 8 (n >>> (8 * j)) := by
  simp [DrData.natLEBytes, List.getD_eq_getElem?_getD, hj]

theorem length_flatMap_range {f : Nat → List (BitVec 8)} {c : Nat} (hf : ∀ k, (f k).length = c) :
    ∀ K, ((List.range K).flatMap f).length = c * K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, List.flatMap_append, ih, hf, Nat.mul_succ]

theorem getD_flatMap_range {f : Nat → List (BitVec 8)} {c : Nat} (hf : ∀ k, (f k).length = c) :
    ∀ (K k j : Nat), k < K → j < c → ((List.range K).flatMap f).getD (c * k + j) 0#8 = (f k).getD j 0#8 := by
  intro K
  induction K with
  | zero => intro k j hk; omega
  | succ K ih =>
    intro k j hk hj
    have hlen := length_flatMap_range hf K
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hkK : k < K
    · have hlt : c * k + j < c * K := by
        have : c * k + c ≤ c * K := by
          have := Nat.mul_le_mul_left c (show k + 1 ≤ K by omega); rw [Nat.mul_succ] at this; exact this
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem?_getD]
      exact ih k j hkK hj
    · have hkK' : k = K := by omega
      subst hkK'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show c * k + j - c * k = j by omega, ← List.getD_eq_getElem?_getD]

theorem blob_getD_dr (j : Nat) (hj : j < 619968) :
    (d180SelData ++ DrData.drData).getD (10704 + j) 0#8 = DrData.drData.getD j 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [d180SelData_length]; omega),
    d180SelData_length, show 10704 + j - 10704 = j by omega, ← List.getD_eq_getElem?_getD]

theorem drData_getD_const (j : Nat) (hj : j < 256) :
    DrData.drData.getD j 0#8 = BitVec.ofNat 8 (DrData.drConstNat >>> (8 * j)) := by
  unfold DrData.drData
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [DrData.natLEBytes_length]; exact hj), ← List.getD_eq_getElem?_getD,
    natLEBytes_getD _ _ _ hj]

theorem drData_getD_row01 (k j : Nat) (hk : k < 20) (hj : j < 16800) :
    DrData.drData.getD (256 + (16800 * k + j)) 0#8 = BitVec.ofNat 8 (WotsCntTab.wotsCntRow01 k >>> (8 * j)) := by
  unfold DrData.drData
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [DrData.natLEBytes_length]; omega), DrData.natLEBytes_length,
    show 256 + (16800 * k + j) - 256 = 16800 * k + j by omega,
    List.getElem?_append_left (by rw [DrData.drRows01_length]; omega), ← List.getD_eq_getElem?_getD]
  unfold DrData.drRows01
  rw [getD_flatMap_range (fun _ => DrData.natLEBytes_length _ _) 20 k j hk hj, natLEBytes_getD _ _ _ hj]

theorem drData_getD_row23 (k j : Nat) (hk : k < 22) (hj : j < 12896) :
    DrData.drData.getD (336256 + (12896 * k + j)) 0#8 = BitVec.ofNat 8 (WotsCntTab.wotsCntRow23 k >>> (8 * j)) := by
  unfold DrData.drData
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [DrData.natLEBytes_length]; omega), DrData.natLEBytes_length,
    List.getElem?_append_right (by rw [DrData.drRows01_length]; omega), DrData.drRows01_length,
    show 336256 + (12896 * k + j) - 256 - 336000 = 12896 * k + j by omega, ← List.getD_eq_getElem?_getD]
  unfold DrData.drRows23
  rw [getD_flatMap_range (fun _ => DrData.natLEBytes_length _ _) 22 k j hk hj, natLEBytes_getD _ _ _ hj]

/-! ### 2. Dwords of the blob -/

/-- An aligned dword of the data blob whose 8 bytes are the low bytes of `x`. -/
theorem selDword {s : MachineState} (h : SelTableAt s) (j x : Nat) (hj8 : j % 8 = 0) (hj : j + 8 ≤ 630672)
    (hb : ∀ m < 8, (d180SelData ++ DrData.drData).getD (j + m) 0#8 = BitVec.ofNat 8 (x >>> (8 * m))) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 j) = BitVec.ofNat 64 x := by
  have hbase : (SEL_BASE + BitVec.ofNat 64 j).toNat = SEL_LO + j := by
    rw [BitVec.toNat_add, SEL_BASE_toNat, BitVec.toNat_ofNat]; unfold SEL_LO; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hal : (SEL_BASE + BitVec.ofNat 64 j).toNat % 8 = 0 := by rw [hbase]; unfold SEL_LO; omega
  have hga := getByte_aligned_eq s (SEL_BASE + BitVec.ofNat 64 j) hal 0 (i / 8) (by omega)
    (by rw [hbase]; unfold SEL_LO; omega)
  have haddr : BitVec.ofNat 64 ((SEL_BASE + BitVec.ofNat 64 j).toNat + (8 * 0 + i / 8)) =
      SEL_BASE + BitVec.ofNat 64 (j + i / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hbase, BitVec.toNat_add, SEL_BASE_toNat, BitVec.toNat_ofNat]
    unfold SEL_LO; omega
  have hz : SEL_BASE + BitVec.ofNat 64 j + BitVec.ofNat 64 (8 * 0) = SEL_BASE + BitVec.ofNat 64 j := by
    simp
  rw [haddr, hz, h (j + i / 8) (by omega), hb (i / 8) (by omega)] at hga
  have h1 := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) hga
  simp only [extractByte_getLsbD, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight] at h1
  have hm8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [show i / 8 * 8 + i % 8 = i by omega] at h1
  simp only [hm8, decide_true, Bool.true_and] at h1
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [← h1, show 8 * (i / 8) + i % 8 = i by omega]

theorem drConst_dword {s : MachineState} (h : SelTableAt s) (i : Nat) (hi : i < 32) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 (10704 + 8 * i)) = BitVec.ofNat 64 (DrData.drConstNat >>> (64 * i)) := by
  apply selDword h _ _ (by omega) (by omega)
  intro m hm
  rw [show 10704 + 8 * i + m = 10704 + (8 * i + m) by omega, blob_getD_dr _ (by omega),
    drData_getD_const _ (by omega), show 8 * (8 * i + m) = 64 * i + 8 * m by ring, Nat.shiftRight_add]

theorem cnt01_dword {s : MachineState} (h : SelTableAt s) (k e : Nat) (hk : k < 20) (he : e < 2100) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 (10960 + 16800 * k + 8 * e)) =
      BitVec.ofNat 64 (WotsCntTab.wotsCntRow01 k >>> (64 * e)) := by
  apply selDword h _ _ (by omega) (by omega)
  intro m hm
  rw [show 10960 + 16800 * k + 8 * e + m = 10704 + (256 + (16800 * k + (8 * e + m))) by omega,
    blob_getD_dr _ (by omega), drData_getD_row01 _ _ hk (by omega),
    show 8 * (8 * e + m) = 64 * e + 8 * m by ring, Nat.shiftRight_add]

theorem cnt23_dword {s : MachineState} (h : SelTableAt s) (k e : Nat) (hk : k < 22) (he : e < 1612) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 (346960 + 12896 * k + 8 * e)) =
      BitVec.ofNat 64 (WotsCntTab.wotsCntRow23 k >>> (64 * e)) := by
  apply selDword h _ _ (by omega) (by omega)
  intro m hm
  rw [show 346960 + 12896 * k + 8 * e + m = 10704 + (336256 + (12896 * k + (8 * e + m))) by omega,
    blob_getD_dr _ (by omega), drData_getD_row23 _ _ hk (by omega),
    show 8 * (8 * e + m) = 64 * e + 8 * m by ring, Nat.shiftRight_add]

/-! ### 3. Multi-limb arithmetic -/

/-- Lexicographic limb comparison is the value comparison. -/
theorem lt3_iff {x0 x1 x2 y0 y1 y2 : Nat} (hx0 : x0 < 2 ^ 64) (hx1 : x1 < 2 ^ 64) (hy0 : y0 < 2 ^ 64)
    (hy1 : y1 < 2 ^ 64) :
    x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 < y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 ↔
      (x2 < y2 ∨ (x2 = y2 ∧ (x1 < y1 ∨ (x1 = y1 ∧ x0 < y0)))) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    omega
  · intro h; omega

theorem lt2_iff {x0 x1 y0 y1 : Nat} (hx0 : x0 < 2 ^ 64) (hy0 : y0 < 2 ^ 64) :
    x0 + 2 ^ 64 * x1 < y0 + 2 ^ 64 * y1 ↔ (x1 < y1 ∨ (x1 = y1 ∧ x0 < y0)) := by
  constructor
  · intro h; by_contra hc; push_neg at hc; omega
  · intro h; omega

theorem bv_toNat_sub64 (a b : Word) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, Nat.add_comm]

theorem bv_ult_toNat (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

end ShrincsGolfCandidate.Bgs4.Machine.DrLemmas
