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
theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ SkSeedInMem s (skSeedOf sk) ∧ SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧
      RodataAt s ∧ ∀ a : Word, 80 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffb20 := rfl
  rw [RodInit.sign_fold]
  set d := RodInit.dataSt RODATA_LO roBytes with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 RODATA_LO)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 := RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)), fun i hi => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * i)).toNat = RODATA_LO + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m2 _ (.inr (by omega)), m1 _ (by omega)]
    exact RodInit.ro_at hi
  · rw [m, m2 _ (.inr h), m1 _ (by omega)]
    exact RodInit.data_zero RODATA_LO 1240 _ _ RodInit.ro_len (by decide) h'
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState submission .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      RodataAt s ∧ ∀ a : Word, 2872 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffb20 := rfl
  rw [RodInit.verify_fold]
  set d := RodInit.dataSt RODATA_LO roBytes with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 RODATA_LO)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2869 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2789 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), fun i hi => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * i)).toNat = RODATA_LO + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.ro_at hi
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero RODATA_LO 1240 _ _ RodInit.ro_len (by decide) h'

end ShrincsGolfCandidate.S2795.Machine.Specs
