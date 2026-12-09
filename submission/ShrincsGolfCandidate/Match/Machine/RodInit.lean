import ShrincsGolfCandidate.Match.Machine.KgDec

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

/-- [zK] The table that `kg_rodec` writes at `KG_SP69`: the layer-3 metadata row, then the top search table. -/
theorem kro_row : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel

private theorem packedLength : kgPacked.length = 228 := by decide +kernel
private theorem packedData : ∀ i < 228, kgPacked.getD i 0#8 = kgData.getD (16 + i) 0#8 := by decide +kernel

theorem kg_leb_data : KgDec.PackedAt (RodInit.dataSt 0xffff10 kgPacked) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xffff10) kgPacked (by decide)
      (by rw [packedLength]; decide) i (by rw [packedLength]; omega)
    rw [bv_ofNat_add] at h
    rw [← packedData i hi, h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [packedLength]; omega), Option.getD_some]
  · have h := RodInit.load_word kgPacked 5 0xffff10 initialMachine
      (by rw [packedLength]; decide) (by rw [packedLength]; decide)
    exact h.trans (by decide +kernel)
  · have h := RodInit.load_word kgPacked 28 0xffff10 initialMachine
      (by rw [packedLength]; decide) (by rw [packedLength]; decide)
    exact h.trans (by decide +kernel)

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt 0xffff10 kgPacked).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff10) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgPacked).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- [zK] The initial state: the decoder stream at `dataBase = 0xffff10`, the secret key at `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xffff10#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ KgDec.PackedAt s := by
  rw [keygen_fold]
  set d := RodInit.dataSt 0xffff10 kgPacked with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff10)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, ?_⟩
  exact kg_leb_data.of_getMem_eq fun a h => by
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by omega))]

/-- [zK] The start-up decoder, from `0x1000` to `0x1004`: the state the old program started in (`sp = KG_SP69`, the table there). -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 2026 2026 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem u (skSeedOf sk) ∧ MetaAt u (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt u (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := keygen_init sk
  obtain ⟨u, hst, hpc, hsp, ha5, ro, m⟩ := KgDec.kg_rodec _ h1 h2 h4
  refine ⟨u, hst, hpc, hsp, ha5, ⟨(m _ (.inl (by decide))).trans h3.1, (m _ (.inl (by decide))).trans h3.2⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add, ro i (by omega)]
    exact kro_row i hi
  · rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = 0xfffd00 + 8 * (16 + i) by unfold KG_SP69; omega, ro (16 + i) (by omega)]
    exact kro_tab i hi

end ShrincsGolfCandidate.S2769.Machine
