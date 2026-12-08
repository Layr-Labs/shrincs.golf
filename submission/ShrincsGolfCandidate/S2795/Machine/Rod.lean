import ShrincsGolfCandidate.S2795.Machine.RodInit

/-! # Lane R: the data section and the initial states -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Fields of a metadata row. -/
def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, htMaxCtr l, K_HIT_144 * htCarryT l, N_HTX l % 2 ^ 64, N_HTX l / 2 ^ 64,
   2 ^ 175 / N_HTX l, dpA l, htDeep l, slotA (1 + htChainOff l), mnodeA (dblOff l)]
theorem roWords_meta : ∀ l < 4, ∀ i < 16, roWords.getD (16 * l + i) 0 = BitVec.ofNat 64 ((metaRow l).getD i 0) := by decide +kernel

theorem MetaAt.get {s : MachineState} {m : Word} {l i : Nat} (h : MetaAt s m l) (hl : l < 4) (hi : i < 16) :
    s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := (h i hi).trans (roWords_meta l hl i hi)

theorem RodataAt.meta {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := fun i hi => by
  rw [← h (16 * l + i) (by omega), ← BitVec.ofNat_add]
  congr 2; omega

/-- Constants of `check_hmsg`, and the radices of the small part that are not 140 or 70. -/
theorem roWords_hmsg : (roWords.drop 64).take 8 = [HMSG_Q1 * HMSG_BASE, HMSG_Q2 * HMSG_MID, HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T,
    HMSG_Q3 * HMSG_MID].map (BitVec.ofNat 64) := by decide +kernel
theorem roWords_head : (roWords.drop 72).take 12 = (smallRad.take 12).map (BitVec.ofNat 64) := by decide +kernel

theorem keygen_init (sk : SecretKey) : let s := initialState submission .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 KG_SP ∧ SkSeedInMem s (skSeedOf sk) ∧ MetaAt s (BitVec.ofNat 64 KG_SP) 3 := by
  have hk : KG_SP = 0xffff80 := rfl
  rw [RodInit.keygen_fold]
  have m : ∀ a, (((RodInit.dataSt KG_SP kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 KG_SP)).getMem a =
    ((RodInit.dataSt KG_SP kroBytes).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  refine ⟨by simp only [MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, fun i hi => ?_⟩
  rw [m, bv_ofNat_add, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
  exact (RodInit.load_word kroBytes i KG_SP _ (by rw [RodInit.kro_len]; decide) (by rw [RodInit.kro_len]; omega)).trans (RodInit.kro_words i hi)

end ShrincsGolfCandidate.S2795.Machine.Specs
