-- Modified 2026-12-17 (Yukon, link T2 = our S3): verifier rank tables generated at boot, after yukonautominer's RankCwGen (submission d3e68eb1, PR 996); pieces adapted from their RankInstall.lean; base Yukon link T1 on Sikloon-btc PR 1000 (215bf696), itself from PiHiker PR 993, PR 984 and matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.RankCwGen
import ShrincsGolfCandidate.Match.Machine.RankInstall

/-! The verifier's rank boot: the procedural generator writes the nine rank sections, then the
unchanged tail unpacker restores the rest of the fixed tail.  The signer keeps `compact`/`code`. -/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s : MachineState}

/-- Masks, the 352-byte generator packet (6 descriptors, 38 weight words) and the tail packet. -/
def cwCompact := masks ++ (CwGen.packet ++ Tail.packed)
/-- The 85-word generator, then the 32-word tail unpacker. -/
def cwCode := CwGen.code ++ Tail.code

theorem cwCompact_len : cwCompact.length = 1248 := by
  rw [cwCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]

theorem cwCode_len : cwCode.length = 117 := by
  rw [cwCode,List.length_append,CwGen.code_len,Tail.code_len]

/-- The generated cells serialize to the signer's rank bytes (both are the nine rank sections). -/
theorem cw_ranks : serial CwGen.expectedCells = ranks := by
  rw [ranks_parts, CwGen.expected_serial_eq]
  all_goals rfl

/-- Restore the original fixed tail without touching bytes below the masks. -/
theorem cwInstall (hc : CodeAt im pc cwCode) (hp : s.pc = pc)
    (d : DataAt cwCompact 0xfffb20 s) :
    ∃ t, Steps im s 24367 24367 t ∧ t.pc = pc+468 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im pc CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [cwCode_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have htail : CodeAt im (pc+340) Tail.code := CodeAt.sub hc 85 32 (by rw [cwCode_len])
  rw [cwCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install hcw hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install htail tp tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,vp.trans (BitVec.add_assoc _ _ _),
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
