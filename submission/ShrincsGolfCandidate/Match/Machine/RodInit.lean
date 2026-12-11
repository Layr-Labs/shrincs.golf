import ShrincsGolfCandidate.Match.Machine.KgBoot
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

/-- The table loaded at `KG_SP69`: the layer-3 metadata row, then the top search table. -/
theorem kro_row : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel
theorem kgData_len : kgData.length = 272 := by decide +kernel

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt 0xfffef0 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 0xfffef0#64 := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- Keygen startup: decode `kgData` into `0xfffd00`, set `sp = a5 = KG_SP69`, jump to `0x1004`. -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 1993 1993 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem u (skSeedOf sk) ∧ MetaAt u (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt u (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  have hfold := keygen_fold sk
  set d := RodInit.dataSt 0xfffef0 kgData with hd
  set s := initialState submission69 .keygen sk with hs
  have hm : ∀ a, s.getMem a = (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun a => by rw [hfold]; rfl
  have hne : ∀ a : Word, 32 ≤ a.toNat → s.getMem a = d.getMem a := fun a h =>
    (hm a).trans (RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h))
  have hleb : KgBoot.KgLebAt s := fun i hi => by
    have ha : 32 ≤ (alignToDword (BitVec.ofNat 64 (0xfffefc + i))).toNat := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
    change s.getByte (BitVec.ofNat 64 (0xfffefc + i)) = _
    rw [MachineState.getByte, hne _ ha]
    change d.getByte (BitVec.ofNat 64 (0xfffefc + i)) = _
    have hg := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffef0) kgData (by decide)
      (by rw [kgData_len]; decide) (12 + i) (by rw [kgData_len]; omega)
    rw [bv_ofNat_add, show 0xfffef0 + (12 + i) = 0xfffefc + i by omega] at hg
    rw [hd, RodInit.dataSt, hg]
    unfold KgBoot.kgStream
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by rw [kgData_len]; omega), Option.getD_some]
  have hpc : s.pc = 0x1000#64 := by rw [hfold]; simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hsp : s.getReg .x2 = 0xfffef0#64 := by rw [hfold]; exact MachineState.getReg_setReg_eq (by decide)
  have hsd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(hm _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
     (hm _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩
  obtain ⟨u, hst, upc, usp, ua5, uw, ulow⟩ := KgBoot.kg_run s hpc hsp hleb
  refine ⟨u, hst, upc, usp, ua5, ⟨(ulow _ (by decide)).trans hsd.1, (ulow _ (by decide)).trans hsd.2⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add]; exact (uw i (by omega)).trans (kro_row i hi)
  · rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = 0xfffd00 + 8 * (16 + i) by unfold KG_SP69; omega]
    exact (uw (16 + i) (by omega)).trans (kro_tab i hi)

end ShrincsGolfCandidate.S2769.Machine
