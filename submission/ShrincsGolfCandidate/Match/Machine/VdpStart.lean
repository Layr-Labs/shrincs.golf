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


open WDp.Dual (split_loaded)
private def vfSetup : List (BitVec 32) := [0x00fa0137#32,0x935ff06f#32]
shrincs_block directSetup := symRun {} vfSetup 0x28d8#64 2

private theorem split_disk {s : MachineState} (x y z : List Byte)
    (hx : x.length = 36016) (hy : y.length = 4896)
    (h : DataAt (x ++ (y ++ z)) diskBase s) :
    DataAt x diskBase s ∧ DataAt z RO_FOLD_ODD s := by
  obtain ⟨first,last⟩ := split_loaded h (by rw [hx])
  have third := (split_loaded last (by rw [hy])).2
  rw [hx,hy] at third
  exact ⟨first,third⟩


private theorem splitVerify {s : MachineState} (h : DataAt verifyDisk diskBase s) :
    DataAt PairedDisk.pool diskBase s ∧ RodataAt s :=
  split_disk PairedDisk.pool (List.replicate 4896 (0#8)) verifyData
    PairedDisk.pool_len List.length_replicate h

private theorem setupSite : CodeAt verifyImage 0x28d8#64 vfSetup :=
  CodeAt.sub codeAt_startup 0 2 (by decide)

private theorem afterLoad (im : Image) (blob extra : List Byte)
    (entry : CodeAt im VF_PC_vf_start [0x0d9010ef#32]) (hb : CodeAt im 0x28d8#64 vfSetup)
    (hs : ∀ {s}, DataAt blob diskBase s → DataAt extra diskBase s ∧ RodataAt s)
    (msg : Message) (pk : PublicKey) (sig : Bytes 2753) (s : MachineState)
    (st : s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 diskBase ∧
      PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 2753 = sig ∧ DataAt blob diskBase s ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < diskBase → s.getMem a = 0) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧
      DataAt extra diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hpc,_,hpk,hmsg,hsig,hro,hzero⟩ := st
  let u := surviveEntry.res.toState s
  let t := directSetup.res.toState u
  have e := symRun_sound surviveEntry entry s hpc
    (by simp [Result.obligs,surviveEntry.res,Oblig.all])
  have f := symRun_sound directSetup hb u rfl
    (by simp [Result.obligs,directSetup.res,Oblig.all])
  obtain ⟨hx,hro'⟩ := hs hro
  refine ⟨t,e.trans f,rfl,rfl,rfl,hpk,hmsg,hsig,hro',hx,?_⟩
  exact fun a lo hi => hzero a lo (by unfold diskBase; omega)

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  exact afterLoad verifyImage verifyDisk PairedDisk.pool codeAt_entry setupSite
    splitVerify msg pk sig (initialState vfSub .verify (msg,pk,sig)) (verify_init msg pk sig)

end Survive
end ShrincsGolfCandidate.S2769.Machine
