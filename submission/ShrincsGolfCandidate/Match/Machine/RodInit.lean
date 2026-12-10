import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.Rod

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

/-- The table loaded at `KG_SP69`: the layer-3 metadata row, then the top search table. -/
theorem kro_len : kroBytes.length = 768 := by decide +kernel
theorem kro_words : ∀ i < 96, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = kroWords.getD i 0 := by decide +kernel
theorem kro_row : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kroBytes).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- The initial state: `kroBytes` at `KG_SP69`, the secret key at `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem s (skSeedOf sk) ∧
      MetaAt s (BitVec.ofNat 64 KG_SP69) 3 ∧ MsTabAt s (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  rw [keygen_fold]
  set d := RodInit.dataSt KG_SP69 kroBytes with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hk : KG_SP69 = 0xfffd00 := rfl
  have hkro : ∀ i < 96, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem (BitVec.ofNat 64 (KG_SP69 + 8 * i)) = kroWords.getD i 0 := fun i hi => by
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
    exact (RodInit.load_word kroBytes i KG_SP69 initialMachine (by rw [kro_len]; decide) (by rw [kro_len]; omega)).trans (kro_words i hi)
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add, hkro i (by omega)]
    exact kro_row i hi
  · rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = KG_SP69 + 8 * (16 + i) by omega, hkro (16 + i) (by omega)]
    exact kro_tab i hi

private def kgEntryCode : List (BitVec 32) := CODE_kg_start.take 1
shrincs_block kgEntry := symRun {} kgEntryCode 0x1000#64 2

/-- One-instruction keygen entry (`mv a5, sp`), from `0x1000` to `0x1004`. -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 1 1 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem u (skSeedOf sk) ∧ MetaAt u (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt u (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := keygen_init sk
  have st := symRun_sound kgEntry (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) _ h1 trivial
  refine ⟨kgEntry.res.toState _, st, rfl, h2, h2, h3, h4, h5⟩

end ShrincsGolfCandidate.S2769.Machine
