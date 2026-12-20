-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): `sg_install_split`: the generator loop and its exit jump sit in dead runtime words at 0x1f90/0x20ac (were 0x71cc/0x72e8); the jumps 0x529c -> 0x1f90 and 0x20ac -> 0x52d8 are re-encoded.
-- Modified 2026-12-18 (Yukon, R1: packer route table): the rank loop is at 0x71cc, its exit jump at 0x72e8 (signer section only).
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): the verifier's tail unpacker (Y1..Y3 section) decodes the info rows from a header/byte stream: `rfetch`, `rmid`, `rbytes`, `rrow`, `vdec_run` (1,937 steps); `Tail.vinstall` 2,488 steps, `vsgCompact` at 0xfffd48 (696 bytes), `vsg_install` 25,879 steps; imports Lz for its byte reads; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): the verifier's tail unpacker (Y1/Y2 section) stores round rows 0, 1, 2 and 14: `copy5`, `vgen_run`, `vfin_run`, `Tail.vinstall` 900 steps, `vsgCompact` at 0xfffc78 (904 bytes), `vsg_install` 24,291 steps; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): the verifier's tail unpacker (Y1 section) stores info rows 0..31 and 48..71: back copy (`vback_run`), row fix (`vfix_run`), `Tail.vinstall` 906 steps, `vsgCompact` at 0xfffc20 (992 bytes), `vsg_install` 24,297 steps; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): appended the verifier's own tail unpacker (`Tail.vcode`, `Tail.vinstall`, 915 steps) and rank install (`vsgCompact` at 0xfffba0, `vsgCode`, `vsg_install`, 24,306 steps through PR 996's `CwGen.cw_install_core`); the signer's definitions are unchanged; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): `sg_install_split`: the entry words of the generator at 0x5268 and its final word at 0x52d8 (in the words of the old pair install), its loop appended at 0x7810 (`CwGen.cw_install_split`), then the unchanged tail unpacker at 0x52dc (24,369 steps).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the signer's rank install from the generator and the tail unpacker (`install` of RankInstall.lean of PR 996, here `sg_install` next to the verifier's unchanged `install`; the generated cells are matched with PiHiker's rank stream by `cw_ranks`); adapted to the PR 993 layout.
-- Bridge the compact procedural rank generator + tail unpacker to the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwGen
import ShrincsGolfCandidate.Match.Machine.Lz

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
0x5268 and a jump at 0x529c to its loop, placed in dead runtime words at 0x1f90; the jump at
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

/-! ## Yukon Y1 (cut C2), Y2 (cut C4), Y3 (cut C3) and Y6 (cut C5): the verifier's own tail unpacker
and rank install

The verifier stores twelve divisor cells (divisors 0..9, 41 and 42: 48 bytes) instead of 44
(176 bytes): divisors 9..40 are all equal.  `Tail.vcode` (41 words) spreads the ten first cells,
fills cells 10..42 with the value of cell 9 that the spread loop leaves in x5, overwrites cells 41
and 42, and then restores the info block, the gap, the rounds and the zeros as `Tail.code` does,
except that (Yukon Y6, replacing Y2's row copies) the info block is a 240-byte stream: a header
nibble per row (byte length 0..8, or 15 = the row equals row i-32) and the row values big-endian,
decoded by one row loop (`vdec_run`); and (Yukon Y3) the rounds store rows
0, 1, 2 and 14 only: rows 3..14 are row 2 plus multiples of 3 << 56, then row 14 is put in place.
Its rank part `vsgCompact` sits at 0xfffd48 (the disk is 816 bytes shorter than X2's), so the generator is
entered through two verifier-only words (`vsgEntry`) and PR 996's relocatable core
(`CwGen.cw_install_core`).  The signer keeps `Tail.code`, `sgCode` and `sgCompact` unchanged. -/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def vheadCode : List (BitVec 32) := [0x00043283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x0a048513#32]
def vfillArgsCode : List (BitVec 32) := [0x21048513#32]
def vfillCode : List (BitVec 32) := [0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0xfea49ae3#32]
def vpatchCode : List (BitVec 32) :=
  [0x00846283#32, 0x00c46303#32, 0xfe54b023#32, 0xfe64b823#32, 0x01040413#32, 0x24048513#32]
def vdecArgsCode : List (BitVec 32) := [0x00040713#32, 0x02540413#32]
def vdecCode : List (BitVec 32) := [0x0084f313#32, 0x00031663#32, 0x00074783#32, 0x00170713#32,
  0x00f7f813#32, 0x0047d793#32, 0x00f00313#32, 0x00681663#32, 0xf004b283#32, 0x0240006f#32,
  0x01040633#32, 0x00000293#32, 0x00c40c63#32, 0x00044303#32, 0x00829293#32, 0x0062e2b3#32,
  0x00140413#32, 0xfec418e3#32, 0x0054b023#32, 0x00848493#32, 0xfaa498e3#32]
def vtoRoundCode : List (BitVec 32) := [0x01848513#32]
def vgenArgsCode : List (BitVec 32) := [0x00300593#32, 0x03859593#32, 0x06048513#32]
def vgenCode : List (BitVec 32) := [0x00b282b3#32, 0x0054b023#32, 0x00848493#32, 0xfea49ae3#32]
def vfinCode : List (BitVec 32) := [0x00043283#32, 0xfe54bc23#32, 0x00840413#32, 0x25048513#32]

def vinfoS : List Byte := [0x21#8,0x10#8,0x21#8,0x12#8,0x85#8,0x86#8,0x23#8,0x82#8,0x21#8,0x11#8,0x21#8,0x12#8,0x85#8,0x86#8,0x26#8,0x82#8,0xff#8,0xf1#8,0xff#8,0xff#8,0xff#8,0xff#8,0xff#8,0xf2#8,0x21#8,0x11#8,0x21#8,0x02#8,0x85#8,0x86#8,0x23#8,0x82#8,0x75#8,0x63#8,0x53#8,0x83#8,0x00#8,0x09#8,0x02#8,0x00#8,0x15#8,0x36#8,0x01#8,0xbb#8,0xb7#8,0xe0#8,0x01#8,0x01#8,0x5c#8,0xad#8,0xf9#8,0xa0#8,0x05#8,0xa7#8,0xcf#8,0x98#8,0x0d#8,0x66#8,0x9c#8,0x3d#8,0xbb#8,0xf4#8,0x1b#8,0xdf#8,0x08#8,0x26#8,0xae#8,0x57#8,0x48#8,0x52#8,0x1a#8,0xbe#8,0x9a#8,0x96#8,0xff#8,0xc1#8,0x90#8,0x02#8,0x00#8,0x25#8,0xe0#8,0x35#8,0xff#8,0xb3#8,0xb0#8,0x00#8,0xff#8,0xc1#8,0x88#8,0x0a#8,0x03#8,0xe0#8,0x09#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xdd#8,0xb7#8,0x02#8,0x01#8,0xa4#8,0x6f#8,0x4c#8,0x35#8,0xb9#8,0x4b#8,0xac#8,0xf7#8,0xfd#8,0x0e#8,0x40#8,0x07#8,0x9b#8,0xe0#8,0x1d#8,0x11#8,0xe6#8,0x44#8,0xd2#8,0x38#8,0x18#8,0xd8#8,0xb3#8,0x9f#8,0xde#8,0xf4#8,0x13#8,0x10#8,0x00#8,0xff#8,0x81#8,0xb8#8,0x03#8,0xc0#8,0x28#8,0x80#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x13#8,0x2b#8,0x40#8,0x09#8,0x01#8,0x9c#8,0x1c#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xd7#8,0x63#8,0x01#8,0x98#8,0x6f#8,0x50#8,0x79#8,0xbb#8,0x4d#8,0x01#8,0x89#8,0x82#8,0x5d#8,0xf4#8,0x91#8,0xa0#8,0x74#8,0x60#8,0x84#8,0x30#8,0x4f#8,0xcc#8,0x38#8,0x42#8,0x6b#8,0xc4#8,0x56#8,0xc0#8,0x6c#8,0xff#8,0x6e#8,0xb0#8,0x01#8,0x38#8,0x2d#8,0xe0#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x3f#8,0xff#8,0xf9#8,0x39#8,0x8d#8,0x7f#8,0xf5#8,0xa2#8,0xcb#8,0xa9#8,0xee#8,0x83#8,0x14#8,0x7c#8,0x6f#8,0xfa#8,0x0e#8,0xec#8,0x0e#8,0xfa#8,0x01#8,0x01#8,0x06#8,0x15#8,0x03#8,0x32#8,0xc3#8,0x0e#8,0x65#8,0x01#8,0xb2#8,0x85#8,0xff#8,0xff#8,0xc8#8,0xd0#8,0xb1#8,0x17#8,0x88#8,0x15#8]

structure VHere (im : Image) (pc : Word) : Prop where
  first : CodeAt im pc vheadCode
  expand : CodeAt im (pc+20) divsCode
  fillArgs : CodeAt im (pc+44) vfillArgsCode
  fill : CodeAt im (pc+48) vfillCode
  patch : CodeAt im (pc+64) vpatchCode
  decArgs : CodeAt im (pc+88) vdecArgsCode
  dec : CodeAt im (pc+96) vdecCode
  gapArgs : CodeAt im (pc+180) toGapCode
  gap : CodeAt im (pc+184) clearCode
  roundArgs : CodeAt im (pc+196) vtoRoundCode
  rows : CodeAt im (pc+200) copyCode
  genArgs : CodeAt im (pc+220) vgenArgsCode
  gen : CodeAt im (pc+232) vgenCode
  fin : CodeAt im (pc+248) vfinCode
  finalPad : CodeAt im (pc+264) clearCode

variable {im : Image} {pc : Word} {s t : MachineState}

shrincs_block vheadBlock := symRun {} vheadCode 0x1000#64 6

shrincs_block vfillArgsBlock := symRun {} vfillArgsCode 0x1000#64 2

shrincs_block vfillBlock := symRun {} vfillCode 0x1000#64 5

shrincs_block vpatchBlock := symRun {} (vpatchCode.drop 2) 0x1000#64 5

shrincs_block vtoRoundBlock := symRun {} vtoRoundCode 0x1000#64 2

shrincs_block vgenArgsBlock := symRun {} vgenArgsCode 0x1000#64 4

shrincs_block vgenBlock := symRun {} vgenCode 0x1000#64 5

shrincs_block vfinBlock := symRun {} vfinCode 0x1000#64 5

private def row (l : List Byte) (i : Nat) : Word := bytesToWordLE ((l.drop (8*i)).take 8)

/-! ### Yukon Y6 (cut C5): the info rows as a header-nibble / big-endian byte stream -/

variable {i : Nat}

/-- The stored info stream: 36 header bytes (a nibble per row: byte length 0..8, or 15 = row i-32),
a zero byte, then the row values big-endian. -/
def sbyte (k : Nat) : Word := (vinfoS.getD k 0).zeroExtend 64
def hdrW (i : Nat) : Word :=
  if i % 2 = 0 then sbyte (i/2) &&& 15#64 else (sbyte (i/2) >>> 4) &&& 15#64
def hdr (i : Nat) : Nat := (hdrW i).toNat
def voff : Nat → Nat
  | 0 => 0
  | i+1 => voff i + (if hdrW i = 15#64 then 0 else hdr i)
def rowW (i : Nat) : Word := bytesToWordLE ((infoBlock.drop (8*i)).take 8)

shrincs_block vdecArgsBlock := symRun {} vdecArgsCode 0x1000#64 3

/-- The registers at the top of the row loop, before row `i`. -/
structure RowRegs (s : MachineState) (i : Nat) : Prop where
  dst : s.getReg .x9 = W (0xfffa70 + 8*i)
  stop : s.getReg .x10 = W 0xfffcb0
  vp : s.getReg .x8 = W (0xfffef0 + (37 + voff i))
  hp : s.getReg .x14 = W (0xfffef0 + (i+1)/2)
  buf : i % 2 = 1 → s.getReg .x15 = sbyte (i/2) >>> 4

structure RowData (s : MachineState) (i : Nat) : Prop where
  wrote : ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = rowW j
  ld : DataAt vinfoS 0xfffef0 s

shrincs_block rparBlock := symRun {} (vdecCode.take 2) 0x1000#64 2
shrincs_block revenBlock := symRun {} ((vdecCode.drop 3).take 4) 0x1000#64 4
shrincs_block roddBlock := symRun {} ((vdecCode.drop 4).take 3) 0x1000#64 3
shrincs_block rtBlock := symRun {} ((vdecCode.drop 7).take 1) 0x1000#64 1
shrincs_block rjBlock := symRun {} ((vdecCode.drop 9).take 1) 0x1000#64 1
shrincs_block rvarBlock := symRun {} ((vdecCode.drop 10).take 3) 0x1000#64 3
shrincs_block rbyteBlock := symRun {} ((vdecCode.drop 14).take 4) 0x1000#64 4
shrincs_block rstBlock := symRun {} ((vdecCode.drop 18).take 3) 0x1000#64 3

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- `lui x8,0x1000 ; addi x8,x8,-696`: x8 points at the masks (0xfffd48). -/
def vsgEntry : List (BitVec 32) := [0x01000437#32, 0xd4840413#32]

shrincs_block vsgEntryBlock := symRun {} vsgEntry 0x1000#64 3

end ShrincsGolfCandidate.S2769.Machine.RankBoot
