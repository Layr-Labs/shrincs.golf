import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

theorem kro_len : kroBytes.length = 768 := by decide +kernel
theorem kro_row : ∀ i < 16, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, bytesToWordLE ((kroBytes.drop (8 * (16 + i))).take 8) = msWords.getD (240 + i) 0 := by decide +kernel

private def dataWords : List Byte → List Word
  | [] => []
  | x :: xs => bytesToWordLE ((x :: xs).take 8) :: dataWords ((x :: xs).drop 8)
termination_by l => l.length

private def storeWords (s : MachineState) (b : Word) : List Word → MachineState
  | [] => s
  | w :: ws => storeWords (s.setMem b w) (b + 8) ws

private theorem store_data_words (s : MachineState) (b : Word) (xs : List Byte) :
    s.writeBytesAsWords b xs = storeWords s b (dataWords xs) := by
  cases xs with
  | nil => rw [MachineState.writeBytesAsWords, dataWords, storeWords]
  | cons x xs =>
    rw [MachineState.writeBytesAsWords, dataWords, storeWords]
    apply store_data_words
termination_by xs.length
decreasing_by simp

private theorem keygen_data_loaded (s : MachineState) (b : Word) :
    s.writeBytesAsWords b (kroBytes.take 761) = s.writeBytesAsWords b kroBytes := by
  rw [store_data_words, store_data_words]
  have h : dataWords (kroBytes.take 761) = dataWords kroBytes := by decide +kernel
  rw [h]

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) (kroBytes.take 761)).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen, keygen_data_loaded]

theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem s (skSeedOf sk) ∧ MetaAt s (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt s (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  have hk : KG_SP69 = 0xfffd00 := rfl
  rw [keygen_fold]
  have m : ∀ a, (((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem a =
    ((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have w : ∀ i < 96, (((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem
      (BitVec.ofNat 64 (KG_SP69 + 8 * i)) = bytesToWordLE ((kroBytes.drop (8 * i)).take 8) := fun i hi => by
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
    exact RodInit.load_word kroBytes i KG_SP69 _ (by rw [kro_len]; decide) (by rw [kro_len]; omega)
  refine ⟨by simp only [MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add, w i (by omega)]
    exact kro_row i hi
  · rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = KG_SP69 + 8 * (16 + i) by omega, w (16 + i) (by omega)]
    exact kro_tab i hi

end ShrincsGolfCandidate.S2769.Machine
