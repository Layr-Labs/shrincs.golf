-- Modified 2026-12-18 by Kasimir. Adapt hashsmasher420 PR 1017 (dff842df) via Sikloon-btc PR 1018 (874a6f59). Place the signer rank loop at 0x1f90 and keep FoldGen.tabCode at 0x156c.
-- Modified 2026-12-18. Port ty-perbole PR 1016 (06d8c1a2) and the compact header from Laz1mov PR 1007 (184985bd) to the shared conversion layout.
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): `sg_install_split`: the entry words of the generator at 0x5268 and its final word at 0x52d8 (in the words of the old pair install), its loop appended at 0x7810 (`CwGen.cw_install_split`), then the unchanged tail unpacker at 0x52dc (24,369 steps).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the signer's rank install from the generator and the tail unpacker (`install` of RankInstall.lean of PR 996, here `sg_install` next to the verifier's unchanged `install`; the generated cells are matched with PiHiker's rank stream by `cw_ranks`); adapted to the PR 993 layout.
-- Bridge the compact procedural rank generator + tail unpacker to the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwGen

/-! # The signer's rank install (`RankCwInstall`)

The signer no longer stores PiHiker's pair dictionary: its second unpack pass leaves
`sgCompact` (the masks, the 352-byte generator packet of PR 996 and the packed tail, 1,248 bytes)
at `0xfffb20`, and `sgCode` (the 85-word generator of PR 996 followed by the 32-word tail
unpacker) restores the original fixed tail from it.  The verifier keeps `compact`, `code` and
`install` of `RankInstall`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- The signer's stored rank part: masks, generator packet and packed tail. -/
def sgCompact := masks ++ (CwGen.packet ++ Tail.packed)

/-- The signer's rank install: the generator, then the tail unpacker. -/
def sgCode := CwGen.code ++ Tail.code

theorem sgCompact_len : sgCompact.length = 1248 := by
  rw [sgCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]

theorem sgCode_len : sgCode.length = 117 := by
  rw [sgCode,List.length_append,CwGen.code_len,Tail.code_len]

/-- The generated cells are PiHiker's rank stream (both are the nine rank sections). -/
theorem cw_ranks : serial CwGen.expectedCells = ranks := by
  rw [CwGen.expected_serial_eq,ranks_parts]
  rfl

/-- Restore the original fixed tail from the signer's compact part, without touching bytes
below the masks. -/
theorem sg_install (hc : CodeAt im pc sgCode) (hp : s.pc = pc)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24367 24367 t ∧ t.pc = pc+468 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im pc CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [sgCode_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have htail : CodeAt im (pc+340) Tail.code := CodeAt.sub hc 85 32 (by rw [sgCode_len])
  rw [sgCompact] at d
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

private theorem jump0 {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

/-- The signer's install with the generator split around the old pair install: its 13 entry words at
0x5268 and a jump at 0x529c to its loop, placed in the dead runtime words at 0x1f90; the jump at
the loop exit (0x20ac) reaches its final word at 0x52d8, which falls into the tail unpacker at 0x52dc. -/
theorem sg_install_split (hE : CodeAt im 0x5268 (CwGen.sl 0 13)) (hjA : CodeAt im 0x529c [0xcf5fc06f#32])
    (hL : CodeAt im 0x1f90 (CwGen.sl 13 71)) (hjB : CodeAt im 0x20ac [0x22c0306f#32])
    (hF : CodeAt im 0x52d8 (CwGen.sl 84 1)) (ht : CodeAt im 0x52dc Tail.code) (hp : s.pc = 0x5268)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24369 24369 t ∧ t.pc = 0x535c ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have djA : decodeInstruction 0xcf5fc06f#32 = some (.base (.JAL .x0 2084084#21)) := rfl
  have djB : decodeInstruction 0x22c0306f#32 = some (.base (.JAL .x0 12844#21)) := rfl
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install_split (pcB := 0x1f5c) (pcF := 0x52d8) hE
    (fun u hu => jump0 ((CodeAt.fetch_at hjA 0 0xcf5fc06f#32 rfl u hu).trans djA) (by rw [hu]; rfl))
    hL
    (fun u hu => jump0 ((CodeAt.fetch_at hjB 0 0x22c0306f#32 rfl u hu).trans djB) (by rw [hu]; rfl))
    hF hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tp' : t.pc = 0x52dc := by rw [tp]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install ht tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,by rw [vp]; rfl,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
