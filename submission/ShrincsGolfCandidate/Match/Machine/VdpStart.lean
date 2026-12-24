import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.BootPack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
namespace Survive
private theorem handoff_eq : handoff = BootPack.vfHandoffCode := by decide +kernel
private theorem bootExt_eq : verifyBootExt = BootPack.vfBootExtCode := by decide +kernel
private theorem bootWords_len366 : bootWords.length = 366 := by decide +kernel
private theorem hole_eq : (bootWords.drop 107).take 118 = BootPack.vfHoleCode := by decide +kernel
private theorem disk_eq : verifyDisk = BootPack.vfDiskPacked := by decide +kernel
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 98095 103225 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩ := verify_init msg pk sig
  have hcH : CodeAt verifyImage 0x28d8#64 BootPack.vfHandoffCode := handoff_eq ▸ codeAt_startup
  have hcX : CodeAt verifyImage 0x34d4#64 BootPack.vfBootExtCode := bootExt_eq ▸ codeAt_verifyBootExt
  have hcK : CodeAt verifyImage 0x30c8#64 BootPack.vfHoleCode := by
    have h := CodeAt.sub codeAt_boot 107 118 (by rw [bootWords_len366]; decide)
    rw [hole_eq] at h
    exact h
  have hdisk' : DataAt BootPack.vfDiskPacked 0xfff9f0 (initialState vfSub .verify (msg, pk, sig)) :=
    disk_eq ▸ hdisk
  obtain ⟨t, hst, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPack.verifyBoot_core codeAt_entry hcH hcX hcK hpc hsp hdisk'
      (fun a ha hb => hzero a (by omega) hb)
  have hlow : ∀ a : Word, a.toNat < 0xfe9cc0 → t.getMem a = (initialState vfSub .verify (msg, pk, sig)).getMem a :=
    fun a ha => hmem a (by simp; omega)
  have hpk' : PkInMem t pk :=
    ⟨(hlow _ (by decide)).trans hpk.1, (hlow _ (by decide)).trans hpk.2⟩
  have hmsg' : MsgInMem t msg := fun i hi =>
    (hlow _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmsg i hi)
  have hsig' : readBuffer t 80 2753 = sig := by
    rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [readBuffer_getLsbD _ _ _ _ hk, readBuffer_getLsbD _ _ _ _ hk]
    have hbyte : t.getByte (BitVec.ofNat 64 (80 + k / 8)) =
        (initialState vfSub .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (80 + k / 8)) := by
      unfold MachineState.getByte
      congr 1
      apply hlow
      have ha : (alignToDword (BitVec.ofNat 64 (80 + k / 8))).toNat ≤ (BitVec.ofNat 64 (80 + k / 8)).toNat := by
        unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
      rw [bv_ofNat_toNat_of_lt (by omega)] at ha
      omega
    rw [hbyte]
  exact ⟨t, hst, htpc, htra, htsp, hpk', hmsg', hsig', hro, hpool,
    fun a lo hi => (hlow a (by omega)).trans (hzero a lo (by unfold vfDiskBase; omega))⟩
end Survive
end ShrincsGolfCandidate.S2769.Machine
