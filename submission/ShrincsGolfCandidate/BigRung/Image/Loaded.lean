/-
Image.Loaded (MLIB). The loader puts the data table in memory: in the initial state of every program of
the submission (`ShrincsGolf.initialState`), `Image.Loaded` holds (the 116 doublewords at `DATA.base`
are `dataDw j`), `sp = DATA.base`, and the inputs are written below 5,360 (they never reach the table).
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

/-- **The embedded tail of the table is loaded** in the initial state of sign and verify: the doublewords
`52 ≤ j < 116` (the count tables, from `DATA.base + 416` on) are `dataDw j`, the 416 bytes below them (the layer
entries and constants, which the setup code of both images writes) are zero, and `sp = DATA.base + 416`. -/
theorem initial_tail (p : Program) (hp : p ≠ .keygen) (input : Input submission.sizes p) :
    (∀ j, 52 ≤ j → j < 116 →
      (initialState submission p input).getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = dataDw j) ∧
    (∀ a : Word, Rv.DATA.base ≤ a.toNat → a.toNat < Rv.DATA.base + 416 →
      (initialState submission p input).getMem a = 0) ∧
    (initialState submission p input).getReg .x2 = BitVec.ofNat 64 (Rv.DATA.base + 416) := by
  have hD : Riscv.dataBase (submission.image p) = Rv.DATA.base + 416 := dataBase_image p hp
  have hlen : (submission.image p).data = tailBytes := image_data p hp
  have hl : tailBytes.length = 500 := tailBytes_length
  refine ⟨?_, ?_, ?_⟩
  · intro j hj0 hj
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low p input) _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; simp only [Rv.DATA]; omega),
      hD, hlen]
    rcases Nat.lt_or_ge j 115 with hj' | hj'
    · have e : Rv.DATA.base + 8 * j = (Rv.DATA.base + 416) + 8 * (j - 52) := by omega
      rw [e, (wbw_getMem tailBytes Riscv.initialMachine (Rv.DATA.base + 416)
        (by rw [hl]; simp only [Rv.DATA]; norm_num)).1 (j - 52) (by rw [hl]; omega)]
      have e2 : List.drop (8 * (j - 52)) tailBytes = List.drop (8 * j) dataBytes := by
        unfold tailBytes; rw [List.drop_drop]
        first | rw [show 416 + 8 * (j - 52) = 8 * j by omega] | rw [show 8 * (j - 52) + 416 = 8 * j by omega]
      rw [e2]; rfl
    · obtain rfl : j = 115 := by omega
      rw [wbw_frame _ _ _ (by rw [hl]; simp only [Rv.DATA]; norm_num) _
        (Or.inr (by rw [hl, BitVec.toNat_ofNat]; simp only [Rv.DATA]; norm_num))]
      have h0 : dataDw 115 = 0 := by
        unfold dataDw; rw [List.drop_eq_nil_of_le (by rw [dataBytes_length]; norm_num)]; rfl
      rw [h0]; rfl
  · intro a ha hb
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low p input) _ (by simp only [Rv.DATA] at ha; omega),
      hD, hlen, wbw_frame _ _ _ (by rw [hl]; simp only [Rv.DATA]; norm_num) _
        (Or.inl (by simp only [Rv.DATA] at hb ⊢; omega))]
    rfl
  · simp only [initialState, hD]
    exact getReg_setReg_x2 _ _

end ShrincsGolfCandidate.BigRung.Image

#print axioms ShrincsGolfCandidate.BigRung.Image.initial_tail
