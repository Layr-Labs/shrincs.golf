-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Direct verifier storage for the paired rank and HT0 tables.
-- Modified 2026-12-17. Reconstruct the verifier tables using the PR 998 generator and PR 1010 bounded rows.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk is the fold payload and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfff910; the decoder starts at 0x33e4; the start-up takes 110,789 steps (was 111,761).
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.VfTape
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
private theorem bootExt_eq : verifyBootExt = BootPack.vfBootExtCode ++ tapeCode := by decide +kernel
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 100131 105261 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩ := verify_init msg pk sig
  have hcH : CodeAt verifyImage 0x28d8#64 BootPack.vfHandoffCode := handoff_eq ▸ codeAt_startup
  have ext : CodeAt verifyImage 0x34d4#64 (BootPack.vfBootExtCode ++ tapeCode) :=
    bootExt_eq ▸ codeAt_verifyBootExt
  have hcX : CodeAt verifyImage 0x34d4#64 BootPack.vfBootExtCode := CodeAt.sub ext 0 176 (by decide)
  have hcT : CodeAt verifyImage 0x3794#64 tapeCode := CodeAt.sub ext 176 25 (by decide)
  have hcV1 : CodeAt verifyImage 0x30c8#64 (RankBoot.sgCode ++ [0x8d5ff06f#32]) := by
    have hb : bootWords.length = 366 := by decide +kernel
    have hs := CodeAt.sub codeAt_boot 107 118 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 107) = 0x30c8#64 := by decide
    have hslice : (bootWords.drop 107).take 118 = RankBoot.sgCode ++ [0x8d5ff06f#32] := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcV2 : CodeAt verifyImage 0x2b50#64 (BootPack.copyWordsCode ++ BootPack.vfExitCode) := by
    have hh : helperWords.length = 200 := helperWords_length
    have hs := CodeAt.sub codeAt_helpers 101 12 (by rw [hh]; decide)
    have hpc' : (0x29bc#64 : Word) + BitVec.ofNat 64 (4 * 101) = 0x2b50#64 := by decide
    have hslice : (helperWords.drop 101).take 12 = BootPack.copyWordsCode ++ BootPack.vfExitCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcCopy : CodeAt verifyImage 0x2b50#64 BootPack.copyWordsCode := CodeAt.sub hcV2 0 8 (by decide)
  obtain ⟨u, su, pu, spu, disk, mu⟩ := VfTape.restore codeAt_entry hcT hcCopy hpc hsp hdisk
  obtain ⟨t, st, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPack.verifyBoot_core hcH hcX hcV1 hcV2 pu spu disk
      (fun a ha hb => (mu a (by simp; omega)).trans (hzero a (by omega) (by unfold vfDiskBase; omega)))
  have hst := su.trans st
  have hlow : ∀ a : Word, a.toNat < 0xfe9cc0 → t.getMem a = (initialState vfSub .verify (msg, pk, sig)).getMem a :=
    fun a ha => (hmem a (by simp; omega)).trans (mu a (by simp; omega))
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
