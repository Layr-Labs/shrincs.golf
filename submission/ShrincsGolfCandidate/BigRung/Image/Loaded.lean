/-
Image.Loaded (MLIB). The loader puts the data table in memory: in the initial state of every program of
the submission (`ShrincsGolf.initialState`), `Image.Loaded` holds (the 79 doublewords at `DATA.base`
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

set_option maxRecDepth 10000 in
theorem imageData_dw : ∀ j < 15, bytesToWordLE ((imageData.drop (8 * j)).take 8) = dataDw (64 + j) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The loaded part of the table**, in the initial state of sign and verify: the entries and constants
(table doublewords 64..78) at `DATA.base + 512 = sp`; the count-table area `DATA.base .. + 512` is still zero
(CNTINIT fills it). -/
theorem initial_data (p : Program) (input : Input submission.sizes p) (hp : p ≠ .keygen := by decide) :
    (∀ j < 15, (initialState submission p input).getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * (64 + j))) =
      dataDw (64 + j)) ∧
    (∀ j < 64, (initialState submission p input).getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = 0) ∧
      (initialState submission p input).getReg .x2 = BitVec.ofNat 64 (Rv.DATA.base + 512) := by
  have hD : Riscv.dataBase (submission.image p) = Rv.DATA.base + 512 := dataBase_image p hp
  have hlen : (submission.image p).data = imageData := by
    cases p
    · exact absurd rfl hp
    · rfl
    · rfl
  have W := wbw_getMem imageData Riscv.initialMachine (Rv.DATA.base + 512)
    (by rw [imageData_length]; simp only [Rv.DATA]; norm_num)
  rw [imageData_length] at W
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low p input) _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; simp only [Rv.DATA]; omega),
      hD, hlen, show Rv.DATA.base + 8 * (64 + j) = Rv.DATA.base + 512 + 8 * j by omega,
      W.1 j (by simpa using hj)]
    exact imageData_dw j hj
  · intro j hj
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low p input) _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; simp only [Rv.DATA]; omega),
      hD, hlen, W.2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]; omega))]
    rfl
  · simp only [initialState, hD]
    exact getReg_setReg_x2 _ _

set_option maxRecDepth 100000 in
theorem keygenData_hw (k : ℕ) (hk : k < 9) :
    extractHalfword (bytesToWordLE ((keygenData.drop (8 * (k / 4))).take 8)) (k % 4) =
      extractHalfword (dataDw (73 + k / 4)) (k % 4) := by
  unfold dataDw keygenData
  interval_cases k <;> decide

set_option maxRecDepth 100000 in
/-- **Keygen's table is loaded**: the nine halfwords at `KDATA` are fields 0..8 of entry 3 (halfwords of
`dataDw 73 .. dataDw 75`), `sp = KDATA`. -/
theorem initial_keygen (sk : Input submission.sizes .keygen) :
    (∀ k < 9, extractHalfword ((initialState submission .keygen sk).getMem
      (BitVec.ofNat 64 (KDATA + 8 * (k / 4)))) (k % 4) = extractHalfword (dataDw (73 + k / 4)) (k % 4)) ∧
      (initialState submission .keygen sk).getReg .x2 = BitVec.ofNat 64 KDATA := by
  have hD : Riscv.dataBase (submission.image .keygen) = KDATA := dataBase_keygen
  have hlen : (submission.image .keygen).data = keygenData := rfl
  constructor
  · intro k hk
    simp only [initialState]
    rw [getMem_setReg, foldl_frame _ _ (inputBuffers_low .keygen sk) _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [KDATA]; omega)]; simp only [KDATA]; omega),
      hD, hlen]
    have := (wbw_getMem keygenData Riscv.initialMachine KDATA
      (by rw [keygenData_length]; simp only [KDATA]; norm_num)).1 (k / 4) (by rw [keygenData_length]; omega)
    rw [this, keygenData_hw k hk]
  · simp only [initialState, hD]
    exact getReg_setReg_x2 _ _

end ShrincsGolfCandidate.BigRung.Image

#print axioms ShrincsGolfCandidate.BigRung.Image.initial_data
