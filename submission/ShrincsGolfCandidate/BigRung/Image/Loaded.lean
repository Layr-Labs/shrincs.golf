/-
Image.Loaded (MLIB). What the loader puts in memory for signing and verification (`ShrincsGolf.initialState`):
the stored part of the table (`tableData`, the first 52 doublewords of `dataDw`) at `0xFFFE60`, `sp = 0xFFFE60`,
and the inputs below 5,360 (they never reach the table). The startup code (`M.Lib.Table`) then establishes
`Image.Loaded` (all 116 doublewords at `DATA.base`).
-/
import ShrincsGolfCandidate.BigRung.Image.Admission
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.Image

open ShrincsGolf RiscvZkvm.Rv64

/-- Doubleword `j` written by `writeBytesAsWords`, and nothing outside the written doublewords. -/
theorem wbw_getMem_aux (n : ℕ) : ∀ (l : List Byte), l.length = n → ∀ (s : MachineState) (B : ℕ),
    B + 8 * ((l.length + 7) / 8) < 2 ^ 64 →
    (∀ j < (l.length + 7) / 8, (s.writeBytesAsWords (BitVec.ofNat 64 B) l).getMem (BitVec.ofNat 64 (B + 8 * j)) =
      bytesToWordLE ((l.drop (8 * j)).take 8)) ∧
    (∀ a : Word, (a.toNat < B ∨ B + 8 * ((l.length + 7) / 8) ≤ a.toNat) →
      (s.writeBytesAsWords (BitVec.ofNat 64 B) l).getMem a = s.getMem a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl s B hB
  match l with
  | [] => exact ⟨fun j hj => absurd hj (by simp), fun a _ => by simp⟩
  | b :: bs =>
    have hrest : ((b :: bs).drop 8).length < (b :: bs).length := by
      simp only [List.length_drop, List.length_cons]; omega
    have hlen : (((b :: bs).drop 8).length + 7) / 8 + 1 = ((b :: bs).length + 7) / 8 := by
      simp only [List.length_drop, List.length_cons]; omega
    have e8 : BitVec.ofNat 64 B + 8 = BitVec.ofNat 64 (B + 8) := by
      have : 1 ≤ ((b :: bs).length + 7) / 8 := by simp only [List.length_cons]; omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
      omega
    obtain ⟨iA, iB⟩ := ih _ (by rw [← hl]; exact hrest) _ rfl (s.setMem (BitVec.ofNat 64 B) (bytesToWordLE ((b :: bs).take 8))) (B + 8)
      (by rw [← hlen] at hB; omega)
    rw [MachineState.writeBytesAsWords, e8]
    constructor
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [iB _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        simp [MachineState.getMem, MachineState.setMem]
      · have := iA (j - 1) (by omega)
        rw [show B + 8 + 8 * (j - 1) = B + 8 * j by omega, List.drop_drop,
          show 8 + 8 * (j - 1) = 8 * j by omega] at this
        exact this
    · intro a ha
      rw [iB a (by omega)]
      apply ShrincsGolfCandidate.BigRung.Rv.getMem_setMem_ne
      intro e; subst e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
      have : 1 ≤ ((b :: bs).length + 7) / 8 := by simp; omega
      omega

theorem wbw_getMem (l : List Byte) (s : MachineState) (B : ℕ) (hB : B + 8 * ((l.length + 7) / 8) < 2 ^ 64) :
    (∀ j < (l.length + 7) / 8, (s.writeBytesAsWords (BitVec.ofNat 64 B) l).getMem (BitVec.ofNat 64 (B + 8 * j)) =
      bytesToWordLE ((l.drop (8 * j)).take 8)) ∧
    (∀ a : Word, (a.toNat < B ∨ B + 8 * ((l.length + 7) / 8) ≤ a.toNat) →
      (s.writeBytesAsWords (BitVec.ofNat 64 B) l).getMem a = s.getMem a) :=
  wbw_getMem_aux _ l rfl s B hB

/-- Writing the inputs: what lies outside `[B, B + 8 ceil(n/8))` is untouched. -/
theorem wbw_frame (s : MachineState) (B : ℕ) (l : List Byte) (hB : B + 8 * ((l.length + 7) / 8) < 2 ^ 64)
    (a : Word) (ha : a.toNat < B ∨ B + 8 * ((l.length + 7) / 8) ≤ a.toNat) :
    (s.writeBytesAsWords (BitVec.ofNat 64 B) l).getMem a = s.getMem a :=
  (wbw_getMem l s B hB).2 a ha

theorem getMem_setReg (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

theorem getReg_setReg_x2 (s : MachineState) (v : Word) : (s.setReg .x2 v).getReg .x2 = v := by
  simp [MachineState.setReg, MachineState.getReg]

/-- The input buffers of every program lie below 5,360 (`SIG` end). -/
theorem inputBuffers_low (p : Program) (input : Input submission.sizes p) :
    ∀ x ∈ inputBuffers submission.sizes submission.layout p input,
      x.1 + 8 * ((x.2.length + 7) / 8) ≤ 5360 := by
  cases p
  · simp [inputBuffers, submission, layout, sizes, bytes, Spec.SIGNATURE_BYTES]
  · obtain ⟨sk, m⟩ := input
    simp [inputBuffers, submission, layout, sizes, bytes, Spec.SIGNATURE_BYTES]
  · obtain ⟨m, pk, sig⟩ := input
    simp [inputBuffers, submission, layout, sizes, bytes, Spec.SIGNATURE_BYTES]

theorem foldl_frame (bufs : List (ℕ × List Byte)) (s : MachineState)
    (h : ∀ x ∈ bufs, x.1 + 8 * ((x.2.length + 7) / 8) ≤ 5360) (a : Word) (ha : 5360 ≤ a.toNat) :
    (bufs.foldl (fun st (o, d) => st.writeBytesAsWords (BitVec.ofNat 64 o) d) s).getMem a = s.getMem a := by
  induction bufs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => h y (by simp [hy]))]
    have := h x (by simp)
    exact wbw_frame s x.1 x.2 (by omega) a (Or.inr (by omega))

set_option maxRecDepth 10000 in
private theorem stored_words : ∀ j : Fin 51, bytesToWordLE ((tableData.drop (8 * j)).take 8) = dataDw j := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem word_51 : dataDw 51 = 0 := by decide +kernel

/-- **The stored table** in the initial state of signing and verification: `dataDw j` for `j < 52` at
`0xFFFE60 + 8 j`, and `sp = 0xFFFE60`. -/
theorem initial_stored (p : Program) (input : Input submission.sizes p) (hp : p ≠ .keygen) :
    (∀ j < 52, (initialState submission p input).getMem (BitVec.ofNat 64 (16776800 + 8 * j)) = dataDw j) ∧
      (initialState submission p input).getReg .x2 = BitVec.ofNat 64 16776800 := by
  have hD : Riscv.dataBase (submission.image p) = 16776800 := dataBase_image p hp
  have hlen : (submission.image p).data = tableData := image_data p hp
  constructor
  · intro j hj
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low p input) _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hD, hlen]
    have hmem := wbw_getMem tableData Riscv.initialMachine 16776800
      (by rw [tableData_length]; norm_num)
    by_cases inside : j < (tableData.length + 7) / 8
    · rw [hmem.1 j inside]
      rw [tableData_length] at inside
      exact stored_words ⟨j, inside⟩
    · have hlast : j = 51 := by rw [tableData_length] at inside; omega
      subst j
      rw [hmem.2 _ (Or.inr (by rw [tableData_length]; decide))]
      exact word_51.symm
  · simp only [initialState, hD]
    exact getReg_setReg_x2 _ _

end ShrincsGolfCandidate.BigRung.Image

#print axioms ShrincsGolfCandidate.BigRung.Image.initial_stored
