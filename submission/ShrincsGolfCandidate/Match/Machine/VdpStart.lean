-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Direct verifier storage for the paired rank and HT0 tables.
-- Modified 2026-12-17. Reconstruct the verifier tables using the PR 998 generator and PR 1010 bounded rows.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk is the fold payload and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfff910; the decoder starts at 0x33e4; the start-up takes 110,789 steps (was 111,761).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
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

private theorem handoff_eq : handoff = BootPack.vfHandoffCode2 := by decide +kernel
private theorem bootExt_eq : verifyBootExt = BootPack.vfBootExtCode2 := by decide +kernel
private theorem bootWords_len366 : bootWords.length = 366 := by decide +kernel
private theorem hole_eq : (bootWords.drop 107).take 118 = BootPack.vfHoleCode2 := by decide
private theorem mainA_eq : (helperWords.drop 101).take 11 = BootPack.vfMainA2 := by decide +kernel
private theorem mainB_eq : (routineWords.drop 132).take 8 = BootPack.vfMainB2 := by decide +kernel
private theorem disk_eq : verifyDisk = BootPack.vfDiskPacked2 := by decide +kernel

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 100458 105588 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩ := verify_init msg pk sig
  have hcH : CodeAt verifyImage 0x28d8#64 BootPack.vfHandoffCode2 := handoff_eq ▸ codeAt_startup
  have hcX : CodeAt verifyImage 0x34d4#64 BootPack.vfBootExtCode2 := bootExt_eq ▸ codeAt_verifyBootExt
  have hcK : CodeAt verifyImage 0x30c8#64 BootPack.vfHoleCode2 := by
    have h := CodeAt.sub codeAt_boot 107 118 (by rw [bootWords_len366]; decide)
    rw [hole_eq] at h
    exact h
  have hcA : CodeAt verifyImage 0x2b50#64 BootPack.vfMainA2 := by
    have h : CodeAt verifyImage 0x2b50#64 ((helperWords.drop 101).take 11) :=
      CodeAt.sub codeAt_helpers 101 11 (by rw [helperWords_length]; decide)
    rw [mainA_eq] at h
    exact h
  have hcB : CodeAt verifyImage 0x1308#64 BootPack.vfMainB2 := by
    have h : CodeAt verifyImage 0x1308#64 ((routineWords.drop 132).take 8) :=
      CodeAt.sub codeAt_routines 132 8 (by rw [routineWords_length]; decide)
    rw [mainB_eq] at h
    exact h
  have hdisk' : DataAt BootPack.vfDiskPacked2 0xfffcb0 (initialState vfSub .verify (msg, pk, sig)) :=
    disk_eq ▸ hdisk
  obtain ⟨t, hst, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPack.verifyBoot_core codeAt_entry hcH hcX hcK hcA hcB hpc hsp hdisk'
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
