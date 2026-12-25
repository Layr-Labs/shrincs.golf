import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwGen
set_option debug.skipKernelTC true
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
0x5214 and a jump at 0x5248 to its loop, appended after the last runtime word at 0x777c; the jump at
the loop exit (0x792c) reaches its final word at 0x5284, which falls into the tail unpacker at 0x5288. -/
theorem sg_install_split (hE : CodeAt im 0x5214 (CwGen.sl 0 13)) (hjA : CodeAt im 0x5248 [0x2d10106f#32])
    (hL : CodeAt im 0x6d18 (CwGen.sl 13 71)) (hjB : CodeAt im 0x6e34 [0xc50fe06f#32])
    (hF : CodeAt im 0x5284 (CwGen.sl 84 1)) (ht : CodeAt im 0x5288 Tail.code) (hp : s.pc = 0x5214)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24369 24369 t ∧ t.pc = 0x5308 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have djA : decodeInstruction 0x2d10106f#32 = some (.base (.JAL .x0 6864#21)) := rfl
  have djB : decodeInstruction 0xc50fe06f#32 = some (.base (.JAL .x0 2090064#21)) := rfl
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install_split (pcB := 0x6ce4) (pcF := 0x5284) hE
    (fun u hu => jump0 ((CodeAt.fetch_at hjA 0 0x2d10106f#32 rfl u hu).trans djA) (by rw [hu]; rfl))
    hL
    (fun u hu => jump0 ((CodeAt.fetch_at hjB 0 0xc50fe06f#32 rfl u hu).trans djB) (by rw [hu]; rfl))
    hF hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tp' : t.pc = 0x5288 := by rw [tp]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install ht tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,by rw [vp]; rfl,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩
end ShrincsGolfCandidate.S2769.Machine.RankBoot
