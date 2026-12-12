import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd80

theorem kro_len : kroBytes.length = 640 := by decide +kernel
theorem kro_words : ∀ i < 80, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = msWords.getD (msWordOff 3 + i) 0 := by decide +kernel

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt KG_SP69 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- The initial state: the top search table is directly in memory at `KG_SP69 = 0xfffd80`, the secret key is at `0`, and `[0x50000, MS_TAB_END)` is `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem s (skSeedOf sk) ∧
      MsTabAt s (BitVec.ofNat 64 KG_SP69) 3 ∧
      (∀ a, 0x50000 ≤ a → a < MS_TAB_END → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) := by
  rw [keygen_fold]
  set d := RodInit.dataSt KG_SP69 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP69)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hME : MS_TAB_END = 0xe10000 := rfl
  have hKG : KG_SP69 = 0xfffd80 := rfl
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, ?_, ?_⟩
  · intro i hi
    have hi80 : i < 80 := by
      have h80 : msWordsLen 3 = 80 := by decide
      omega
    have hto : (BitVec.ofNat 64 KG_SP69 + BitVec.ofNat 64 (8 * i)).toNat = KG_SP69 + 8 * i := by
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [hto]; omega)), bv_ofNat_add]
    have hw := RodInit.load_word kroBytes i KG_SP69 initialMachine (by rw [kro_len]; decide) (by rw [kro_len]; omega)
    exact hw.trans (kro_words i hi80)
  · intro a h1 h2 _
    have hto : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [hto]; omega))]
    exact RodInit.load_ne initialMachine KG_SP69 640 kgData (BitVec.ofNat 64 a) kro_len (by decide) (.inl (by rw [hto]; omega))

shrincs_block kgStart0 := symRun {} (CODE_kg_start.take 1) 0x1000#64 5

/-- The first instruction (`lui x3, 0x1`) sets `gp = 0x1000`, from `0x1000` to `0x1004`. -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 1 1 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x3 = 0x1000#64 ∧ SkSeedInMem u (skSeedOf sk) ∧
      MsTabAt u (BitVec.ofNat 64 KG_SP69) 3 ∧ (∀ a, 0x50000 ≤ a → a < MS_TAB_END → a % 8 = 0 → u.getMem (BitVec.ofNat 64 a) = 0#64) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := keygen_init sk
  have hs := symRun_sound kgStart0 (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) (initialState submission69 .keygen sk) h1 trivial
  have hmem : ∀ a, (kgStart0.res.toState (initialState submission69 .keygen sk)).getMem a = (initialState submission69 .keygen sk).getMem a :=
    SymState.memEq_of_nil rfl _ _
  have hreg : RegsPreserved [.x3] (initialState submission69 .keygen sk) (kgStart0.res.toState (initialState submission69 .keygen sk)) :=
    SymState.regsPreserved rfl _ _
  exact ⟨_, hs, rfl, (hreg .x2 (by decide)).trans h2, rfl, ⟨(hmem _).trans h3.1, (hmem _).trans h3.2⟩,
    fun i hi => (hmem _).trans (h4 i hi), fun a h1' h2' h8 => (hmem _).trans (h5 a h1' h2' h8)⟩

end ShrincsGolfCandidate.S2769.Machine
