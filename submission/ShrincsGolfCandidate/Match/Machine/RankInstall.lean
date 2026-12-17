-- Bridge the compact procedural rank generator + tail unpacker to the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.TailFinish

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

def masks := part 6
def rest := (dataSections.drop 16).flatMap Prod.snd
def compact := masks ++ (CwGen.packet ++ Tail.packed)
def code := CwGen.code ++ Tail.code

theorem masks_len : masks.length = 16 := by decide +kernel

theorem rest_len : rest.length = 2128 := by
  have aux (xs : List (Nat × List Byte)) :
      (xs.flatMap Prod.snd).length = ((xs.map fun (a,d) => (a,d.length)).map Prod.snd).sum := by
    rw [List.length_flatMap,List.map_map]
    rfl
  rw [rest,aux,List.map_drop,dataSections_layout]
  rfl

theorem compact_len : compact.length = 1248 := by
  rw [compact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]

theorem code_len : code.length = 117 := by
  rw [code,List.length_append,CwGen.code_len,Tail.code_len]

theorem orig : DpBoot.fixedTail = masks ++ (ranks ++ rest) := by
  have h : dataSections.drop 6 =
      (0xffcf70,part 6) :: (0xffcf80,part 7) :: (0xffd380,part 8) ::
      (0xffd780,part 9) :: (0xffd790,part 10) :: (0xffdf90,part 11) ::
      (0xffdfa0,part 12) :: (0xffe7a0,part 13) :: (0xffe7b0,part 14) ::
      (0xffefb0,part 15) :: dataSections.drop 16 := by rfl
  rw [DpBoot.fixedTail,h,ranks_parts]
  simp only [List.flatMap_cons,List.append_assoc,rest,masks]

/-- Restore the original fixed tail without touching bytes below the masks. -/
theorem install (hc : CodeAt im pc code) (hp : s.pc = pc)
    (d : DataAt compact 0xfffb20 s) :
    ∃ t, Steps im s 24367 24367 t ∧ t.pc = pc+468 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im pc CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [code_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have htail : CodeAt im (pc+340) Tail.code := by
    have h := CodeAt.sub hc 85 32 (by rw [code_len])
    exact h
  rw [compact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len]) (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install hcw hp m x
  change DataAt masks 0xffcf70 t at tm
  change DataAt ranks 0xffcf80 t at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install htail tp tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,vp.trans (BitVec.add_assoc _ _ _),
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
