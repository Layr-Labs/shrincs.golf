-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version (the verifier's tail unpacker (`vcode`, `vinstall`) as RKursatV's verifier expects it (PR 1043's version has prasincs's VC/VC2 hops); the signer part (`sgCode`, `sg_install`) is the same in both), for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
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

def vheadCode : List (BitVec 32) := [0x00043283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32]
def vdivsFillInit : List (BitVec 32) := [0x2b048513#32, 0x0a048593#32]
def vdivsFillLoop : List (BitVec 32) :=
  [0x00b4f663#32, 0x00846283#32, 0x00440413#32, 0x0054b023#32,
   0x0004b423#32, 0x01048493#32, 0xfea494e3#32]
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

/-- The verifier's tail unpacker (66 words). -/
def vcode := vheadCode ++ vdivsFillInit ++ vdivsFillLoop ++ vpatchCode ++
  vdecArgsCode ++ vdecCode ++
  toGapCode ++ clearCode ++ vtoRoundCode ++ copyCode ++ vgenArgsCode ++ vgenCode ++ vfinCode ++
  clearCode

theorem vcode_len : vcode.length = 66 := rfl

/-- The stored divisor cells: divisors 0..9, 41 and 42. -/
def vdivCells : List (BitVec 32) := divCells.take 10 ++ (divCells.drop 41).take 2
def vinfoS : List Byte := [0x21#8,0x10#8,0x21#8,0x12#8,0x85#8,0x86#8,0x23#8,0x82#8,0x21#8,0x11#8,0x21#8,0x12#8,0x85#8,0x86#8,0x26#8,0x82#8,0xff#8,0xf1#8,0xff#8,0xff#8,0xff#8,0xff#8,0xff#8,0xf2#8,0x21#8,0x11#8,0x21#8,0x02#8,0x85#8,0x86#8,0x23#8,0x82#8,0x75#8,0x63#8,0x53#8,0x83#8,0x00#8,0x09#8,0x02#8,0x00#8,0x15#8,0x36#8,0x01#8,0xbb#8,0xb7#8,0xe0#8,0x01#8,0x01#8,0x5c#8,0xad#8,0xf9#8,0xa0#8,0x05#8,0xa7#8,0xcf#8,0x98#8,0x0d#8,0x66#8,0x9c#8,0x3d#8,0xbb#8,0xf4#8,0x1b#8,0xdf#8,0x08#8,0x26#8,0xae#8,0x57#8,0x48#8,0x52#8,0x1a#8,0xbe#8,0x9a#8,0x96#8,0xff#8,0xc1#8,0x90#8,0x02#8,0x00#8,0x25#8,0xe0#8,0x35#8,0xff#8,0xb3#8,0xb0#8,0x00#8,0xff#8,0xc1#8,0x88#8,0x0a#8,0x03#8,0xe0#8,0x09#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xdd#8,0xb7#8,0x02#8,0x01#8,0xa4#8,0x6f#8,0x4c#8,0x35#8,0xb9#8,0x4b#8,0xac#8,0xf7#8,0xfd#8,0x0e#8,0x40#8,0x07#8,0x9b#8,0xe0#8,0x1d#8,0x11#8,0xe6#8,0x44#8,0xd2#8,0x38#8,0x18#8,0xd8#8,0xb3#8,0x9f#8,0xde#8,0xf4#8,0x13#8,0x10#8,0x00#8,0xff#8,0x81#8,0xb8#8,0x03#8,0xc0#8,0x28#8,0x80#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x13#8,0x2b#8,0x40#8,0x09#8,0x01#8,0x9c#8,0x1c#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xd7#8,0x63#8,0x01#8,0x98#8,0x6f#8,0x50#8,0x79#8,0xbb#8,0x4d#8,0x01#8,0x89#8,0x82#8,0x5d#8,0xf4#8,0x91#8,0xa0#8,0x74#8,0x60#8,0x84#8,0x30#8,0x4f#8,0xcc#8,0x38#8,0x42#8,0x6b#8,0xc4#8,0x56#8,0xc0#8,0x6c#8,0xff#8,0x6e#8,0xb0#8,0x01#8,0x38#8,0x2d#8,0xe0#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x3f#8,0xff#8,0xf9#8,0x39#8,0x8d#8,0x7f#8,0xf5#8,0xa2#8,0xcb#8,0xa9#8,0xee#8,0x83#8,0x14#8,0x7c#8,0x6f#8,0xfa#8,0x0e#8,0xec#8,0x0e#8,0xfa#8,0x01#8,0x01#8,0x06#8,0x15#8,0x03#8,0x32#8,0xc3#8,0x0e#8,0x65#8,0x01#8,0xb2#8,0x85#8,0xff#8,0xff#8,0xc8#8,0xd0#8,0xb1#8,0x17#8,0x88#8,0x15#8]

theorem hvinfoS : vinfoS.length = 240 := by decide +kernel

/-- The stored round rows: 0, 1, 2 and 14. -/
def vrounds := rounds.take 24 ++ rounds.drop 112
def vpacked := limit ++ (serial vdivCells ++ (vinfoS ++ vrounds))

theorem hvdiv : vdivCells.length = 12 := by decide +kernel
theorem hvdivs : (serial vdivCells).length = 48 := by rw [size,hvdiv]
theorem hvrnd : vrounds.length = 32 := by decide +kernel
theorem vlen : vpacked.length = 328 := by
  simp only [vpacked,List.length_append,hlimit,hvdivs,hvinfoS,hvrnd]

/-- Divisor `k` is stored cell `vix k`. -/
def vix (k : Nat) : Nat := if k < 10 then k else if k < 41 then 9 else k - 31

theorem vcell : ∀ k < 43, divCells.getD k 0 = vdivCells.getD (vix k) 0 := by decide +kernel

structure VHere (im : Image) (pc : Word) : Prop where
  first : CodeAt im pc vheadCode
  fillInit : CodeAt im (pc+16) vdivsFillInit
  fillLoop : CodeAt im (pc+24) vdivsFillLoop
  patch : CodeAt im (pc+52) vpatchCode
  decArgs : CodeAt im (pc+76) vdecArgsCode
  dec : CodeAt im (pc+84) vdecCode
  gapArgs : CodeAt im (pc+168) toGapCode
  gap : CodeAt im (pc+172) clearCode
  roundArgs : CodeAt im (pc+184) vtoRoundCode
  rows : CodeAt im (pc+188) copyCode
  genArgs : CodeAt im (pc+208) vgenArgsCode
  gen : CodeAt im (pc+220) vgenCode
  fin : CodeAt im (pc+236) vfinCode
  finalPad : CodeAt im (pc+252) clearCode

variable {im : Image} {pc : Word} {s t : MachineState}

theorem vplaced (h : CodeAt im pc vcode) : VHere im pc :=
  ⟨by have t := CodeAt.sub h 0 4 (by decide)
      rw [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at t
      exact t,
   CodeAt.sub h 4 2 (by decide),CodeAt.sub h 6 7 (by decide),
   CodeAt.sub h 13 6 (by decide),CodeAt.sub h 19 2 (by decide),CodeAt.sub h 21 21 (by decide),
   CodeAt.sub h 42 1 (by decide),
   CodeAt.sub h 43 3 (by decide),CodeAt.sub h 46 1 (by decide),CodeAt.sub h 47 5 (by decide),
   CodeAt.sub h 52 3 (by decide),CodeAt.sub h 55 4 (by decide),CodeAt.sub h 59 4 (by decide),
   CodeAt.sub h 63 3 (by decide)⟩

private theorem vstop_iff {d e : Nat} (h : d ≤ e) (h' : e ≤ MEMORY_BYTES) :
    W d = W e ↔ d = e := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  rw [← BitVec.toNat_inj,W,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]

shrincs_block vheadBlock := symRun {} vheadCode 0x1000#64 5

theorem vfirst_run (h : CodeAt im pc vheadCode) (hp : s.pc = pc)
    (hx8 : s.getReg .x8 = W 0xfffeb8) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (x : DataAt limit 0xfffeb8 s) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ t.getReg .x8 = W 0xfffeb8 ∧ t.getReg .x9 = W 0xfff7c0 ∧
      DataAt (part 16) 0xfff7b0 t ∧ MemEqOutside [(0xfff7b0,0xfff7c0)] s t := by
  have step := symRun_reloc vheadBlock rfl h s hp (by
    simp only [Result.obligs,vheadBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx8,hx9]
    decide)
  let p := vheadBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vheadBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 16,hx8,?_,?_,?_⟩
  · change s.getReg .x9 + 16#64 = _
    rw [hx9]
    rfl
  · intro i hi
    rw [htop] at hi
    have h0 := x 0 (by rw [hlimit];decide)
    have h' : i=0 ∨ i=1 := by omega
    rw [show t = vheadBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    rcases h' with rfl | rfl <;>
      simp only [vheadBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,hx9,hx8,BitVec.add_zero]
    · exact h0
    · rfl
  · apply region s p .x9 hx9 (len:=16) (by decide)
    intro kv hk
    simp only [vheadBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩

/-- One pass of the spread loop, also naming the value it leaves in x5. -/
theorem one_spread5 {s : MachineState} {a d e : Nat} (hc : CodeAt im pc divsCode) (hp : s.pc = pc)
    (r : Args s a d e) (ha : Enough .spread a 1) (hd : d%8 = 0) (hb : d+16 ≤ e)
    (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if d+16=e then pc + W (4*6) else pc) ∧
      Args t (a+4) (d+16) e ∧
      (∀ j, 8*j<16 → t.getMem (W (d+8*j)) = if j=0 then Op.value .spread s a else 0) ∧
      MemEqOutside [(d,d+16)] s t ∧ t.getReg .x5 = Op.value .spread s a := by
  have nd : d+16 ≤ MEMORY_BYTES := hb.trans he
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound : a+4+8 ≤ MEMORY_BYTES := ha.2
  have aa : a%4=0 := ha.1
  have valid : accessValid (W (a+8)) 4 = true := by
    apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have fg : fetch im s = some (.base (.LWU .x5 .x8 8#12)) :=
    (CodeAt.fetch_at hc 0 0x00846283#32 rfl s (by simpa using hp)).trans rfl
  let u := (s.setReg .x5 ((read s (a+8)).zeroExtend 64)).setPC (pc+4)
  have add : s.getReg .x8 + 8#64 = W (a+8) := by rw [r.src,W,W,BitVec.ofNat_add]
  have su : Steps im s 1 1 u := by
    refine Steps.step fg ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 8#12 = 8#64 from rfl,add,valid,if_true,hp,u,read]
  have htail : CodeAt im (pc+4) (divsCode.drop 1) := CodeAt.sub hc 1 5 (by decide)
  have dst : u.getReg .x9 = W d := r.dst
  have stop : u.getReg .x10 = W e := r.stop
  have val : u.getReg .x5 = (read s (a+8)).zeroExtend 64 := by
    unfold u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
  have go := symRun_reloc divsBlock rfl htail u rfl (by
    simp only [Result.obligs,divsBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := divsBlock.res.pc.eval u + (pc+4-0x1000#64)
  let t := divsBlock.res.st.toState u p
  have dn : u.getReg .x9 + 16#64 = W (d+16) := by rw [dst,W,W,BitVec.ofNat_add]
  refine ⟨t,su.trans go,?_,⟨?_,dn,stop⟩,?_,?_,?_⟩
  · change t.pc = if d+16=e then pc+24#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [divsBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,stop,vstop_iff hb he]
    split_ifs
    · exact bv_reloc_off pc 4#64 4116#64 24#64 rfl
    · exact (bv_reloc_off pc 4#64 4092#64 0#64 rfl).trans (BitVec.add_zero pc)
  · change s.getReg .x8 + 4#64 = W (a+4)
    rw [r.src,W,W,BitVec.ofNat_add]
  · intro j hj
    have ne : W d ≠ W d + 8#64 := by
      rw [W,bv_ofNat_add]
      intro z
      have hi := congrArg BitVec.toNat z
      rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at hi
      omega
    have hj' : j=0 ∨ j=1 := by omega
    rw [show t = divsBlock.res.st.toState u p from rfl,SymState.toState_getMem]
    rcases hj' with rfl | rfl <;>
      simp only [divsBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,dst,val,BitVec.add_zero,
        Nat.mul_zero,Nat.add_zero,Nat.mul_one,Op.value,show W (d+8) = W d + 8#64 by rw [W,W,BitVec.ofNat_add],
        ne,Ne.symm ne,if_true,if_false,Nat.one_ne_zero] <;> rfl
  · change MemEqOutside [(d,d+16)] u (divsBlock.res.st.toState u p)
    apply region u p .x9 dst (len:=16) nd
    intro kv hk
    simp only [divsBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  · change (divsBlock.res.st.toState u p).getReg .x5 = _
    rw [(SymState.regsPreserved (clob := [.x8,.x9]) (st := divsBlock.res.st) rfl u p) .x5 (by decide)]
    exact val

private theorem enough_spread {a n : Nat} (h : Enough .spread a n) :
    a%4 = 0 ∧ a+4*n+8 ≤ MEMORY_BYTES := by
  unfold Enough at h
  simpa [Op.inc] using h

private theorem spread_enough {a n : Nat} (h1 : a%4 = 0) (h2 : a+4*n+8 ≤ MEMORY_BYTES) :
    Enough .spread a n := by
  unfold Enough
  simpa [Op.inc] using And.intro h1 h2

/-- The spread loop (`repeat_run .spread`), also naming the value of its last cell left in x5. -/
theorem spread5 (hc : CodeAt im pc divsCode) : ∀ (n : Nat) {s : MachineState} {a d e : Nat},
    s.pc = pc → Args s a d e → Enough .spread a (n+1) → d%8=0 → d+16*(n+1)=e →
    e ≤ MEMORY_BYTES → e ≤ a →
    ∃ t, Steps im s (6*(n+1)) (6*(n+1)) t ∧ t.pc = pc + W (4*6) ∧ Args t (a+4*(n+1)) e e ∧
      Written .spread a d (n+1) s t ∧ MemEqOutside [(d,e)] s t ∧
      t.getReg .x5 = Op.value .spread s (a+4*n) := by
  intro n
  induction n with
  | zero =>
    intro s a d e hp r ha hd len size below
    obtain ⟨h1,h2⟩ := enough_spread ha
    obtain ⟨t,st,tp,tr,tw,tf,t5⟩ := one_spread5 hc hp r (spread_enough h1 (by omega)) hd (by omega) size
    rw [if_pos (by omega)] at tp
    obtain rfl : e = d+16 := by omega
    refine ⟨t,st,tp,?_,?_,tf,by simpa using t5⟩
    · rw [show a+4*(0+1) = a+4 by omega]
      exact tr
    · intro i hi j hj
      obtain rfl : i = 0 := by omega
      have v := tw j (by simpa [Op.pitch] using hj)
      simp only [Nat.mul_zero,Nat.add_zero]
      exact v
  | succ n ih =>
    intro s a d e hp r ha hd len size below
    obtain ⟨h1,h2⟩ := enough_spread ha
    obtain ⟨u,su,up,ur,uw,uf,_⟩ := one_spread5 hc hp r (spread_enough h1 (by omega)) hd (by omega) size
    rw [if_neg (by omega)] at up
    obtain ⟨t,ut,tp,tr,tw,tf,t5⟩ := ih up ur (spread_enough (by omega) (by omega)) (by omega)
      (by omega) size (by omega)
    refine ⟨t,?_,tp,?_,?_,merge uf tf (by omega) (by omega),?_⟩
    · rw [show 6*(n+1+1) = 6+6*(n+1) by omega]
      exact su.trans ut
    · rw [show a+4*(n+1+1) = a+4+4*(n+1) by omega]
      exact tr
    · rintro (_|i) hi j hj
      · have hj' : 8*j < 16 := by simpa [Op.pitch] using hj
        have hm : MEMORY_BYTES = 2^24 := rfl
        simp only [Nat.mul_zero,Nat.add_zero]
        rw [read_away tf (by omega) (by omega)]
        exact uw j hj'
      · have v := tw i (by omega) j hj
        rw [preserved uf (by simp only [Op.inc]; omega)
          (spread_enough (by simp only [Op.inc]; omega) (by simp only [Op.inc]; omega))] at v
        simp only [Op.pitch,Op.inc] at v ⊢
        rw [show d + 16*(i+1) + 8*j = d+16+16*i+8*j by omega, show a + 4*(i+1) = a+4+4*i by omega]
        exact v
    · rw [t5,show a+4+4*n = a+4*(n+1) by omega]
      exact preserved uf (by omega)
        (spread_enough (by omega) (by omega))

shrincs_block vdivsFillInitBlock := symRun {} vdivsFillInit 0x1000#64 3

theorem vdivsFillInit_run {a : Nat} (h : CodeAt im pc vdivsFillInit) (hp : s.pc = pc)
    (hx8 : s.getReg .x8 = W a) (hx9 : s.getReg .x9 = W 0xfff7c0) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ Args t a 0xfff7c0 0xfffa70 ∧
      t.getReg .x11 = W 0xfff860 ∧ t.getReg .x5 = s.getReg .x5 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc vdivsFillInitBlock rfl h s hp trivial
  let p := vdivsFillInitBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vdivsFillInitBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 8,⟨hx8,hx9,?_⟩,?_,rfl,fun _ => rfl⟩
  · change s.getReg .x9 + 688#64 = _
    rw [hx9]; rfl
  · change s.getReg .x9 + 160#64 = _
    rw [hx9]; rfl

private theorem vdivsFill_step {s : MachineState} {a d m e : Nat}
    (hc : CodeAt im pc vdivsFillLoop) (hp : s.pc = pc)
    (r : Args s a d e) (h11 : s.getReg .x11 = W m)
    (hd : d%8 = 0) (hb : d+16 ≤ e) (he : e ≤ MEMORY_BYTES)
    (hm_le : m ≤ MEMORY_BYTES) (ha_valid : d < m → Enough .spread a 1) :
    ∃ t, Steps im s (if d < m then 7 else 5) (if d < m then 7 else 5) t ∧
      t.pc = (if d+16=e then pc + W 28 else pc) ∧
      Args t (if d < m then a+4 else a) (d+16) e ∧
      t.getReg .x11 = W m ∧
      t.getReg .x5 = (if d < m then Op.value .spread s a else s.getReg .x5) ∧
      t.getMem (W d) = (if d < m then Op.value .spread s a else s.getReg .x5) ∧
      t.getMem (W (d+8)) = 0 ∧
      MemEqOutside [(d,d+16)] s t := by
  have nd : d+16 ≤ MEMORY_BYTES := hb.trans he
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hdd8 : accessValid (W d) 8 = true := by
    apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hdd8' : accessValid (W (d+8)) 8 = true := by
    apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have ne : W d ≠ W (d+8) := by
    intro z; have hi := congrArg BitVec.toNat z
    rw [W,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at hi; omega
  have bgeu_f : fetch im s = some (.base (.BGEU .x9 .x11 12#13)) :=
    (CodeAt.fetch_at hc 0 0x00b4f663#32 rfl s (by simpa using hp)).trans rfl
  by_cases lt : d < m
  · simp only [if_pos lt]
    have ha := ha_valid lt
    have bound : a+4+8 ≤ MEMORY_BYTES := ha.2
    have aa : a%4 = 0 := ha.1
    have cmp_false : (s.getReg .x9).ult (s.getReg .x11) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]
      rw [r.dst, h11, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    let s1 := s.setPC (pc + 4)
    have st1 : Steps im s 1 1 s1 := by
      refine Steps.step bgeu_f ?_ (Steps.refl _)
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, cmp_false, hp, s1]
    have lwu_f : fetch im s1 = some (.base (.LWU .x5 .x8 8#12)) :=
      (CodeAt.fetch_at hc 1 0x00846283#32 rfl s1 (by change (pc + 4) = _; rfl)).trans rfl
    have valid_a : accessValid (W (a+8)) 4 = true := by
      apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have add_a : s.getReg .x8 + 8#64 = W (a+8) := by
      rw [r.src, W, W, BitVec.ofNat_add]
    let s2 := (s1.setReg .x5 ((read s (a+8)).zeroExtend 64)).setPC (pc + 8)
    have st2 : Steps im s1 1 1 s2 := by
      refine Steps.step lwu_f ?_ (Steps.refl _)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        show signExtend12 8#12 = 8#64 from rfl,
        show s1.getReg .x8 = s.getReg .x8 from rfl,
        show s1.getWord32 = s.getWord32 from rfl,
        show s1.pc = pc + 4#64 from rfl,
        add_a, valid_a, if_true, s2, read,
        BitVec.add_assoc, show (4#64:Word)+4#64=8#64 from rfl]
      rfl
    have addi8_f : fetch im s2 = some (.base (.ADDI .x8 .x8 4#12)) :=
      (CodeAt.fetch_at hc 2 0x00440413#32 rfl s2 (by change (pc + 8) = _; rfl)).trans rfl
    let s3 := (s2.setReg .x8 (W (a+4))).setPC (pc + 12)
    have st3 : Steps im s2 1 1 s3 := by
      refine Steps.step addi8_f ?_ (Steps.refl _)
      have : s2.getReg .x8 + 4#64 = W (a+4) := by
        change s.getReg .x8 + 4#64 = _; rw [r.src, W, W, BitVec.ofNat_add]
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, this,
        show s2.pc = pc + 8#64 from rfl, s3, BitVec.add_assoc,
        show signExtend12 4#12 = 4#64 from rfl, show (8#64:Word)+4#64=12#64 from rfl]
    have sd0_f : fetch im s3 = some (.base (.SD .x9 .x5 0#12)) :=
      (CodeAt.fetch_at hc 3 0x0054b023#32 rfl s3 (by change (pc + 12) = _; rfl)).trans rfl
    let s4 := (s3.setMem (W d) (Op.value .spread s a)).setPC (pc + 16)
    have st4 : Steps im s3 1 1 s4 := by
      refine Steps.step sd0_f ?_ (Steps.refl _)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        show s3.getReg .x9 = s.getReg .x9 from rfl,
        show s3.getReg .x5 = (read s (a+8)).zeroExtend 64 from rfl,
        show s3.pc = pc + 12#64 from rfl,
        r.dst, hdd8, if_true, s4, Op.value, BitVec.add_assoc,
        show (12#64:Word)+4#64=16#64 from rfl]
      rfl
    have sd8_f : fetch im s4 = some (.base (.SD .x9 .x0 8#12)) :=
      (CodeAt.fetch_at hc 4 0x0004b423#32 rfl s4 (by change (pc + 16) = _; rfl)).trans rfl
    let s5 := (s4.setMem (W (d+8)) 0#64).setPC (pc + 20)
    have st5 : Steps im s4 1 1 s5 := by
      refine Steps.step sd8_f ?_ (Steps.refl _)
      have ad8 : s4.getReg .x9 + 8#64 = W (d+8) := by
        change s.getReg .x9 + 8#64 = _; rw [r.dst, W, W, BitVec.ofNat_add]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        show signExtend12 8#12 = 8#64 from rfl,
        show s4.getReg .x0 = 0#64 from rfl,
        show s4.pc = pc + 16#64 from rfl,
        ad8, hdd8', if_true, s5, BitVec.add_assoc,
        show (16#64:Word)+4#64=20#64 from rfl]
      rfl
    have addi9_f : fetch im s5 = some (.base (.ADDI .x9 .x9 16#12)) :=
      (CodeAt.fetch_at hc 5 0x01048493#32 rfl s5 (by change (pc + 20) = _; rfl)).trans rfl
    let s6 := (s5.setReg .x9 (W (d+16))).setPC (pc + 24)
    have st6 : Steps im s5 1 1 s6 := by
      refine Steps.step addi9_f ?_ (Steps.refl _)
      have ad16 : s5.getReg .x9 + 16#64 = W (d+16) := by
        change s.getReg .x9 + 16#64 = _; rw [r.dst, W, W, BitVec.ofNat_add]
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ad16,
        show s5.pc = pc + 20#64 from rfl, s6, BitVec.add_assoc,
        show signExtend12 16#12 = 16#64 from rfl, show (20#64:Word)+4#64=24#64 from rfl]
    have bne_f : fetch im s6 = some (.base (.BNE .x9 .x10 8168#13)) :=
      (CodeAt.fetch_at hc 6 0xfea494e3#32 rfl s6 (by change (pc + 24) = _; rfl)).trans rfl
    let t := s6.setPC (if d+16=e then pc + W 28 else pc)
    have st7 : Steps im s6 1 1 t := by
      refine Steps.step bne_f ?_ (Steps.refl _)
      have : (s6.getReg .x9 != s6.getReg .x10) = !(decide (d+16=e)) := by
        change (W (d+16) != s.getReg .x10) = _
        rw [r.stop]; by_cases h : d+16=e <;> simp [h, vstop_iff hb he]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, this, t]
      by_cases h : d+16=e
      · simp [h, show s6.pc = pc + 24#64 from rfl, BitVec.add_assoc, W]
      · simp [h, show s6.pc = pc + 24#64 from rfl, BitVec.add_assoc,
          show signExtend13 8168#13 = (-24 : Word) from rfl]
    refine ⟨t, st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans st7))))), rfl,
      ⟨by rfl, by rfl, r.stop⟩, h11, by rfl, ?_, by simp [t, s6, s5, s4, ne], ?_⟩
    · simp [t, s6, s5, s4, ne]
    · intro q hq
      have hq' : ¬(d ≤ q.toNat ∧ q.toNat < d+16) := by
        have := hq (d, d+16) List.mem_cons_self; omega
      have hne0 : q ≠ W d := fun heq => hq' (by rw [heq, W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hne8 : q ≠ W (d+8) := fun heq => hq' (by rw [heq, W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      simp [t, s6, s5, s4, s3, s2, s1, hne0, hne8]
  · simp only [if_neg lt]
    have cmp_true : (s.getReg .x9).ult (s.getReg .x11) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]
      rw [r.dst, h11, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    let s3 := s.setPC (pc + 12)
    have st1 : Steps im s 1 1 s3 := by
      refine Steps.step bgeu_f ?_ (Steps.refl _)
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, cmp_true, hp, s3,
        show signExtend13 12#13 = 12#64 from rfl]
    have sd0_f : fetch im s3 = some (.base (.SD .x9 .x5 0#12)) :=
      (CodeAt.fetch_at hc 3 0x0054b023#32 rfl s3 (by change (pc + 12) = _; rfl)).trans rfl
    let s4 := (s3.setMem (W d) (s.getReg .x5)).setPC (pc + 16)
    have st4 : Steps im s3 1 1 s4 := by
      refine Steps.step sd0_f ?_ (Steps.refl _)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        show s3.getReg .x9 = s.getReg .x9 from rfl,
        show s3.getReg .x5 = s.getReg .x5 from rfl,
        show s3.pc = pc + 12#64 from rfl,
        r.dst, hdd8, if_true, s4, BitVec.add_assoc,
        show (12#64:Word)+4#64=16#64 from rfl]
      rfl
    have sd8_f : fetch im s4 = some (.base (.SD .x9 .x0 8#12)) :=
      (CodeAt.fetch_at hc 4 0x0004b423#32 rfl s4 (by change (pc + 16) = _; rfl)).trans rfl
    let s5 := (s4.setMem (W (d+8)) 0#64).setPC (pc + 20)
    have st5 : Steps im s4 1 1 s5 := by
      refine Steps.step sd8_f ?_ (Steps.refl _)
      have ad8 : s4.getReg .x9 + 8#64 = W (d+8) := by
        change s.getReg .x9 + 8#64 = _; rw [r.dst, W, W, BitVec.ofNat_add]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        show signExtend12 8#12 = 8#64 from rfl,
        show s4.getReg .x0 = 0#64 from rfl,
        show s4.pc = pc + 16#64 from rfl,
        ad8, hdd8', if_true, s5, BitVec.add_assoc,
        show (16#64:Word)+4#64=20#64 from rfl]
      rfl
    have addi9_f : fetch im s5 = some (.base (.ADDI .x9 .x9 16#12)) :=
      (CodeAt.fetch_at hc 5 0x01048493#32 rfl s5 (by change (pc + 20) = _; rfl)).trans rfl
    let s6 := (s5.setReg .x9 (W (d+16))).setPC (pc + 24)
    have st6 : Steps im s5 1 1 s6 := by
      refine Steps.step addi9_f ?_ (Steps.refl _)
      have ad16 : s5.getReg .x9 + 16#64 = W (d+16) := by
        change s.getReg .x9 + 16#64 = _; rw [r.dst, W, W, BitVec.ofNat_add]
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ad16,
        show s5.pc = pc + 20#64 from rfl, s6, BitVec.add_assoc,
        show signExtend12 16#12 = 16#64 from rfl, show (20#64:Word)+4#64=24#64 from rfl]
    have bne_f : fetch im s6 = some (.base (.BNE .x9 .x10 8168#13)) :=
      (CodeAt.fetch_at hc 6 0xfea494e3#32 rfl s6 (by change (pc + 24) = _; rfl)).trans rfl
    let t := s6.setPC (if d+16=e then pc + W 28 else pc)
    have st7 : Steps im s6 1 1 t := by
      refine Steps.step bne_f ?_ (Steps.refl _)
      have : (s6.getReg .x9 != s6.getReg .x10) = !(decide (d+16=e)) := by
        change (W (d+16) != s.getReg .x10) = _
        rw [r.stop]; by_cases h : d+16=e <;> simp [h, vstop_iff hb he]
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, this, t]
      by_cases h : d+16=e
      · simp [h, show s6.pc = pc + 24#64 from rfl, BitVec.add_assoc, W]
      · simp [h, show s6.pc = pc + 24#64 from rfl, BitVec.add_assoc,
          show signExtend13 8168#13 = (-24 : Word) from rfl]
    refine ⟨t, st1.trans (st4.trans (st5.trans (st6.trans st7))), rfl,
      ⟨r.src, by rfl, r.stop⟩, h11, by rfl, ?_, by simp [t, s6, s5, s4, ne], ?_⟩
    · simp [t, s6, s5, s4, ne]
    · intro q hq
      have hq' : ¬(d ≤ q.toNat ∧ q.toNat < d+16) := by
        have := hq (d, d+16) List.mem_cons_self; omega
      have hne0 : q ≠ W d := fun heq => hq' (by rw [heq, W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hne8 : q ≠ W (d+8) := fun heq => hq' (by rw [heq, W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      simp [t, s6, s5, s4, s3, hne0, hne8]

theorem vdivsFill_spread (hc : CodeAt im pc vdivsFillLoop) : ∀ (n : Nat) {s : MachineState} {a d m e : Nat},
    s.pc = pc → Args s a d e → s.getReg .x11 = W m → Enough .spread a (n+1) →
    d%8 = 0 → d+16*(n+1) ≤ e → d+16*(n+1) ≤ m → m ≤ MEMORY_BYTES → e ≤ MEMORY_BYTES → e ≤ a →
    ∃ t, Steps im s (7*(n+1)) (7*(n+1)) t ∧ t.pc = (if d+16*(n+1)=e then pc + W 28 else pc) ∧
      Args t (a+4*(n+1)) (d+16*(n+1)) e ∧ t.getReg .x11 = W m ∧
      Written .spread a d (n+1) s t ∧ MemEqOutside [(d,d+16*(n+1))] s t ∧
      t.getReg .x5 = Op.value .spread s (a+4*n) := by
  intro n
  induction n with
  | zero =>
    intro s a d m e hp r h11 ha hd hb hm1 hm2 he below
    have hm_le : m ≤ MEMORY_BYTES := hm2
    have hdm : d < m := by omega
    have ha1 : Enough .spread a 1 := spread_enough (by simp [Enough, Op.inc] at ha; omega) (by simp [Enough, Op.inc] at ha; omega)
    obtain ⟨t,st,tp,tr,t11,t5,m0,m8,tf⟩ := vdivsFill_step hc hp r h11 hd (by omega) he hm_le (fun _ => ha1)
    rw [if_pos hdm] at st tr t5 m0
    refine ⟨t, by simpa using st, by simpa using tp, by simpa using tr, t11, ?_, by simpa using tf, by simpa using t5⟩
    intro i hi j hj
    obtain rfl : i = 0 := by omega
    have : j = 0 ∨ j = 1 := by simp [Op.pitch] at hj; omega
    rcases this with rfl | rfl
    · simpa [Op.pitch, Op.inc] using m0
    · simpa [Op.pitch, Op.inc] using m8
  | succ n ih =>
    intro s a d m e hp r h11 ha hd hb hm1 hm2 he below
    have hdm : d < m := by omega
    have ha1 : Enough .spread a 1 := spread_enough (by simp [Enough, Op.inc] at ha; omega) (by simp [Enough, Op.inc] at ha; omega)
    obtain ⟨u,su,up,ur,u11,u5,um0,um8,uf⟩ := vdivsFill_step hc hp r h11 hd (by omega) he hm2 (fun _ => ha1)
    rw [if_pos hdm] at su ur u5 um0
    rw [if_neg (by omega)] at up
    have ha_next : Enough .spread (a + 4) (n + 1) := by
      simp only [Enough, Op.inc, if_true] at ha ⊢
      exact ⟨by omega, by omega⟩
    obtain ⟨t,ut,tp,tr,t11,tw,tf,t5⟩ := ih up ur u11 ha_next (by omega) (by omega) (by omega) hm2 he (by omega)
    refine ⟨t, ?_, by simpa [show d+16+16*(n+1) = d+16*(n+1+1) by omega] using tp,
      by simpa [show a+4+4*(n+1) = a+4*(n+1+1) by omega, show d+16+16*(n+1) = d+16*(n+1+1) by omega] using tr,
      t11, ?_, ?_, ?_⟩
    · rw [show 7*(n+1+1) = 7+7*(n+1) by omega]; exact su.trans ut
    · rintro (_|i) hi j hj
      · have : j = 0 ∨ j = 1 := by simp [Op.pitch] at hj; omega
        have hm : MEMORY_BYTES = 2^24 := rfl
        rcases this with rfl | rfl
        · simpa [Op.pitch] using (read_away tf (by omega) (by omega)).trans um0
        · simpa [Op.pitch] using (read_away tf (by omega) (by omega)).trans um8
      · have v := tw i (by omega) j hj
        simp only [Op.inc] at v ⊢
        have ha_mod : (a + 4 + 4 * i) % 4 = 0 := by simp [Enough, Op.inc] at ha; omega
        have he_mem : a + 4 + 4 * i + 12 ≤ MEMORY_BYTES := by simp [Enough, Op.inc] at ha; omega
        have hp_val : Op.value .spread u (a + 4 + 4 * i) = Op.value .spread s (a + 4 + 4 * i) :=
          preserved uf (by omega) (spread_enough ha_mod he_mem)
        rw [hp_val] at v
        simpa [Op.pitch, show d+16*(i+1) = d+16+16*i by omega, show a+4*(i+1) = a+4+4*i by omega] using v
    · simpa [show d+16+16*(n+1) = d+16*(n+1+1) by omega] using merge uf tf (by omega) (by omega)
    · rw [t5, show a+4+4*n = a+4*(n+1) by omega]
      exact preserved uf (by omega) (spread_enough (by simp [Enough, Op.inc] at ha; omega) (by simp [Enough, Op.inc] at ha; omega))

theorem vdivsFill_fill (hc : CodeAt im pc vdivsFillLoop) : ∀ (n : Nat) {s : MachineState} {a d m : Nat},
    s.pc = pc → Args s a d (d+16*(n+1)) → s.getReg .x11 = W m → m ≤ d →
    d%8 = 0 → d+16*(n+1) ≤ MEMORY_BYTES →
    ∃ t, Steps im s (5*(n+1)) (5*(n+1)) t ∧ t.pc = pc + W 28 ∧
      Args t a (d+16*(n+1)) (d+16*(n+1)) ∧ t.getReg .x11 = W m ∧
      (∀ i < n+1, t.getMem (W (d+16*i)) = s.getReg .x5 ∧ t.getMem (W (d+16*i+8)) = 0) ∧
      MemEqOutside [(d,d+16*(n+1))] s t := by
  intro n
  induction n with
  | zero =>
    intro s a d m hp r h11 hm_le hd hb
    obtain ⟨t,st,tp,tr,t11,t5,m0,m8,tf⟩ := vdivsFill_step hc hp r h11 hd (by omega) hb (by omega) (fun h => absurd h (by omega))
    rw [if_neg (by omega)] at st tr t5 m0
    rw [if_pos (by omega)] at tp
    refine ⟨t, by simpa using st, tp, by simpa using tr, t11, ?_, by simpa using tf⟩
    intro i hi; obtain rfl : i = 0 := by omega
    exact ⟨by simpa using m0, by simpa using m8⟩
  | succ n ih =>
    intro s a d m hp r h11 hm_le hd hb
    obtain ⟨u,su,up,ur,u11,u5,um0,um8,uf⟩ := vdivsFill_step hc hp r h11 hd (by omega) hb (by omega) (fun h => absurd h (by omega))
    rw [if_neg (by omega)] at su ur u5 um0
    rw [if_neg (by omega)] at up
    have ur' : Args u a (d+16) ((d+16)+16*(n+1)) := by
      refine ⟨ur.src, ur.dst, by rw [ur.stop]; congr 1; omega⟩
    obtain ⟨t,ut,tp,tr,t11,tw,tf⟩ := ih up ur' u11 (by omega) (by omega) (by omega)
    have tf' := merge uf tf (by omega) (by omega)
    rw [show d+16+16*(n+1) = d+16*(n+1+1) by omega] at tf'
    refine ⟨t, by rw [show 5*(n+1+1) = 5+5*(n+1) by omega]; exact su.trans ut, tp,
      by simpa [show d+16+16*(n+1) = d+16*(n+1+1) by omega] using tr, t11, ?_, tf'⟩
    rintro (_|i) hi
    · simpa using And.intro ((read_away tf (by omega) (by omega)).trans um0) ((read_away tf (by omega) (by omega)).trans um8)
    · obtain ⟨v0,v8⟩ := tw i (by omega)
      rw [u5] at v0
      simpa [show d+16*(i+1) = d+16+16*i by omega] using And.intro v0 v8

shrincs_block vpatchBlock := symRun {} (vpatchCode.drop 2) 0x1000#64 5

/-- Cells 41 and 42: two loads from the stored cells, two stores below x9, then the info block
arguments (`addi x8,x8,16 ; addi x10,x9,576`). -/
theorem vpatch_run {s : MachineState} (hc : CodeAt im pc vpatchCode) (hp : s.pc = pc)
    (h8 : s.getReg .x8 = W 0xfffee0) (h9 : s.getReg .x9 = W 0xfffa70) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+24 ∧ Args t 0xfffef0 0xfffa70 0xfffcb0 ∧
      t.getMem (W 0xfffa50) = (read s 0xfffee8).zeroExtend 64 ∧
      t.getMem (W 0xfffa58) = s.getMem (W 0xfffa58) ∧
      t.getMem (W 0xfffa60) = (read s 0xfffeec).zeroExtend 64 ∧
      t.getMem (W 0xfffa68) = s.getMem (W 0xfffa68) ∧
      MemEqOutside [(0xfffa50,0xfffa70)] s t := by
  have v1 : accessValid (W 0xfffee8) 4 = true := by decide
  have v2 : accessValid (W 0xfffeec) 4 = true := by decide
  have f1 : fetch im s = some (.base (.LWU .x5 .x8 8#12)) :=
    (CodeAt.fetch_at hc 0 0x00846283#32 rfl s (by simpa using hp)).trans rfl
  have a1 : s.getReg .x8 + 8#64 = W 0xfffee8 := by rw [h8]; rfl
  let u := (s.setReg .x5 ((read s 0xfffee8).zeroExtend 64)).setPC (pc+4)
  have su : Steps im s 1 1 u := by
    refine Steps.step f1 ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 8#12 = 8#64 from rfl,a1,v1,if_true,hp,u,read]
  have u8 : u.getReg .x8 = W 0xfffee0 := by
    unfold u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact h8
  have u9 : u.getReg .x9 = W 0xfffa70 := by
    unfold u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact h9
  have f2 : fetch im u = some (.base (.LWU .x6 .x8 12#12)) :=
    (CodeAt.fetch_at hc 1 0x00c46303#32 rfl u rfl).trans rfl
  have a2 : u.getReg .x8 + 12#64 = W 0xfffeec := by rw [u8]; rfl
  let u2 := (u.setReg .x6 ((read s 0xfffeec).zeroExtend 64)).setPC (u.pc+4)
  have su2 : Steps im u 1 1 u2 := by
    refine Steps.step f2 ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 12#12 = 12#64 from rfl,a2,v2,if_true,u2,read]
    rfl
  have hu2 : u2.pc = pc+8 := by
    show (pc+4)+4 = pc+8
    rw [BitVec.add_assoc]
    rfl
  have w8 : u2.getReg .x8 = W 0xfffee0 := by
    unfold u2
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact u8
  have w9 : u2.getReg .x9 = W 0xfffa70 := by
    unfold u2
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact u9
  have w5 : u2.getReg .x5 = (read s 0xfffee8).zeroExtend 64 := by
    unfold u2 u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
  have w6 : u2.getReg .x6 = (read s 0xfffeec).zeroExtend 64 := by
    unfold u2
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ Reg.x0)]
  have wm : ∀ q, u2.getMem q = s.getMem q := fun _ => rfl
  have hb : CodeAt im (pc+8) (vpatchCode.drop 2) := CodeAt.sub hc 2 4 (by decide)
  have go := symRun_reloc vpatchBlock rfl hb u2 hu2 (by
    simp only [Result.obligs,vpatchBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,w9]
    decide)
  let p := vpatchBlock.res.pc.eval u2 + (pc+8-0x1000#64)
  let t := vpatchBlock.res.st.toState u2 p
  have mt (q : Word) : t.getMem q = memEval u2 vpatchBlock.res.st.mem q := by
    rw [show t = vpatchBlock.res.st.toState u2 p from rfl,SymState.toState_getMem]
  refine ⟨t,(su.trans su2).trans go,?_,⟨?_,w9,?_⟩,?_,?_,?_,?_,?_⟩
  · exact bv_reloc_off pc 8#64 4112#64 24#64 rfl
  · change u2.getReg .x8 + 16#64 = _
    rw [w8]
    rfl
  · change u2.getReg .x9 + 576#64 = _
    rw [w9]
    rfl
  · rw [mt]
    simp only [vpatchBlock.res,memEval,Addr.eval,E.eval,w9,w5,w6]
    rw [if_neg (by decide),if_pos (by decide)]
  · rw [mt]
    simp only [vpatchBlock.res,memEval,Addr.eval,E.eval,w9,w5,w6]
    rw [if_neg (by decide),if_neg (by decide)]
    rfl
  · rw [mt]
    simp only [vpatchBlock.res,memEval,Addr.eval,E.eval,w9,w5,w6]
    rw [if_pos (by decide)]
  · rw [mt]
    simp only [vpatchBlock.res,memEval,Addr.eval,E.eval,w9,w5,w6]
    rw [if_neg (by decide),if_neg (by decide)]
    rfl
  · intro q hq
    rw [mt,← wm q]
    apply memEval_eq_of_ne
    intro kv hk
    simp only [vpatchBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have out := hq _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,BinOp.eval,w9] at out <;> exact absurd out (by decide)

/-- One pass of the copy loop, also naming the value it leaves in x5. -/
theorem one_copy5 {s : MachineState} {a d e : Nat} (hc : CodeAt im pc copyCode) (hp : s.pc = pc)
    (r : Args s a d e) (ha : Enough .copy a 1) (hd : d%8 = 0) (hb : d+8 ≤ e)
    (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if d+8=e then pc + W (4*5) else pc) ∧
      Args t (a+8) (d+8) e ∧ t.getMem (W d) = Op.value .copy s a ∧
      MemEqOutside [(d,d+8)] s t ∧ t.getReg .x5 = Op.value .copy s a := by
  have nd : d+8 ≤ MEMORY_BYTES := le_trans hb he
  have aa : a%8=0 := ha.1
  have na : a+8 ≤ MEMORY_BYTES := ha.2
  have go := symRun_reloc copyBlock rfl hc s hp (by
    simp only [Result.obligs,copyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.src,r.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide)
  let p := copyBlock.res.pc.eval s + (pc-0x1000#64)
  let t := copyBlock.res.st.toState s p
  have dn : s.getReg .x9 + 8#64 = W (d+8) := by rw [r.dst,W,W,BitVec.ofNat_add]
  refine ⟨t,go,?_,⟨?_,dn,r.stop⟩,?_,?_,?_⟩
  · change t.pc = if d+8=e then pc+20#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [copyBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,r.stop,vstop_iff hb he]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4116#64 20#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · change s.getReg .x8 + 8#64 = W (a+8)
    rw [r.src,W,W,BitVec.ofNat_add]
  · rw [show t = copyBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [copyBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,r.dst,r.src,BitVec.add_zero,if_true,
      Op.value]
  · apply region s p .x9 r.dst (len:=8) nd
    intro kv hk
    simp only [copyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩
  · simp only [t,SymState.toState_getReg,copyBlock.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,
      r.src,BitVec.add_zero,Op.value]

private theorem enough_copy {a n : Nat} (h : Enough .copy a n) :
    a%8 = 0 ∧ a+8*n ≤ MEMORY_BYTES := by
  unfold Enough at h
  simpa [Op.inc] using h

private theorem copy_enough {a n : Nat} (h1 : a%8 = 0) (h2 : a+8*n ≤ MEMORY_BYTES) :
    Enough .copy a n := by
  unfold Enough
  simpa [Op.inc] using And.intro h1 h2

/-- The copy loop (`repeat_run .copy`), also naming the value of its last row left in x5. -/
theorem copy5 (hc : CodeAt im pc copyCode) : ∀ (n : Nat) {s : MachineState} {a d e : Nat},
    s.pc = pc → Args s a d e → Enough .copy a (n+1) → d%8=0 → d+8*(n+1)=e →
    e ≤ MEMORY_BYTES → e ≤ a →
    ∃ t, Steps im s (5*(n+1)) (5*(n+1)) t ∧ t.pc = pc + W (4*5) ∧ Args t (a+8*(n+1)) e e ∧
      Written .copy a d (n+1) s t ∧ MemEqOutside [(d,e)] s t ∧
      t.getReg .x5 = Op.value .copy s (a+8*n) := by
  intro n
  induction n with
  | zero =>
    intro s a d e hp r ha hd len size below
    obtain ⟨h1,h2⟩ := enough_copy ha
    obtain ⟨t,st,tp,tr,tw,tf,t5⟩ := one_copy5 hc hp r (copy_enough h1 (by omega)) hd (by omega) size
    rw [if_pos (by omega)] at tp
    obtain rfl : e = d+8 := by omega
    refine ⟨t,st,tp,?_,?_,tf,by simpa using t5⟩
    · rw [show a+8*(0+1) = a+8 by omega]
      exact tr
    · intro i hi j hj
      obtain rfl : i = 0 := by omega
      have hj' : j = 0 := by simp only [Op.pitch] at hj; omega
      subst hj'
      simpa using tw
  | succ n ih =>
    intro s a d e hp r ha hd len size below
    obtain ⟨h1,h2⟩ := enough_copy ha
    obtain ⟨u,su,up,ur,uw,uf,_⟩ := one_copy5 hc hp r (copy_enough h1 (by omega)) hd (by omega) size
    rw [if_neg (by omega)] at up
    obtain ⟨t,ut,tp,tr,tw,tf,t5⟩ := ih up ur (copy_enough (by omega) (by omega)) (by omega)
      (by omega) size (by omega)
    refine ⟨t,?_,tp,?_,?_,merge uf tf (by omega) (by omega),?_⟩
    · rw [show 5*(n+1+1) = 5+5*(n+1) by omega]
      exact su.trans ut
    · rw [show a+8*(n+1+1) = a+8+8*(n+1) by omega]
      exact tr
    · rintro (_|i) hi j hj
      · have hj' : j = 0 := by simp only [Op.pitch] at hj; omega
        subst hj'
        have hm : MEMORY_BYTES = 2^24 := rfl
        simp only [Nat.mul_zero,Nat.add_zero,if_true]
        rw [read_away tf (by omega) (by omega)]
        exact uw
      · have v := tw i (by omega) j hj
        rw [preserved uf (by simp only [Op.inc]; omega)
          (copy_enough (by simp only [Op.inc]; omega) (by simp only [Op.inc]; omega))] at v
        simp only [Op.pitch,Op.inc] at v ⊢
        rw [show d + 8*(i+1) + 8*j = d+8+8*i+8*j by omega, show a + 8*(i+1) = a+8+8*i by omega]
        exact v
    · rw [t5,show a+8+8*n = a+8*(n+1) by omega]
      exact preserved uf (by omega) (copy_enough (by omega) (by omega))

theorem vtoGap_run {a : Nat} (h : CodeAt im pc toGapCode) (hp : s.pc = pc)
    (r : Args s a 0xfffcb0 0xfffcb0) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ Args t a 0xfffcb0 0xfffd38 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc toGapBlock rfl h s hp trivial
  let p := toGapBlock.res.pc.eval s + (pc-0x1000#64)
  let t := toGapBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 4,⟨r.src,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x9 + 136#64 = _
    rw [r.dst]
    rfl

shrincs_block vtoRoundBlock := symRun {} vtoRoundCode 0x1000#64 2

theorem vtoRound_run {a : Nat} (h : CodeAt im pc vtoRoundCode) (hp : s.pc = pc)
    (r : Args s a 0xfffd38 0xfffd38) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ Args t a 0xfffd38 0xfffd50 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc vtoRoundBlock rfl h s hp trivial
  let p := vtoRoundBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vtoRoundBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 4,⟨r.src,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x9 + 24#64 = _
    rw [r.dst]
    rfl

/-- The step of the round rows 2..13: `3 << 56`. -/
abbrev rstep : Nat := 216172782113783808

shrincs_block vgenArgsBlock := symRun {} vgenArgsCode 0x1000#64 4

theorem vgenArgs_run {a : Nat} (h : CodeAt im pc vgenArgsCode) (hp : s.pc = pc)
    (r : Args s a 0xfffd50 0xfffd50) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ Args t a 0xfffd50 0xfffdb0 ∧
      t.getReg .x11 = W rstep ∧ t.getReg .x5 = s.getReg .x5 ∧ ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc vgenArgsBlock rfl h s hp trivial
  let p := vgenArgsBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vgenArgsBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 12,⟨r.src,r.dst,?_⟩,?_,rfl,fun _ => rfl⟩
  · change s.getReg .x9 + 96#64 = _
    rw [r.dst]
    rfl
  · rfl

shrincs_block vgenBlock := symRun {} vgenCode 0x1000#64 5

theorem vgen_one {s : MachineState} {d e : Nat} (hc : CodeAt im pc vgenCode) (hp : s.pc = pc)
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W e) (hd : d%8 = 0) (hb : d+8 ≤ e)
    (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if d+8=e then pc + W 16 else pc) ∧
      t.getReg .x9 = W (d+8) ∧ RegsPreserved [.x5,.x9] s t ∧
      t.getReg .x5 = s.getReg .x5 + s.getReg .x11 ∧
      t.getMem (W d) = s.getReg .x5 + s.getReg .x11 ∧ MemEqOutside [(d,d+8)] s t := by
  have nd : d+8 ≤ MEMORY_BYTES := hb.trans he
  have go := symRun_reloc vgenBlock rfl hc s hp (by
    simp only [Result.obligs,vgenBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h9,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := vgenBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vgenBlock.res.st.toState s p
  have dn : s.getReg .x9 + 8#64 = W (d+8) := by rw [h9,W,W,BitVec.ofNat_add]
  refine ⟨t,go,?_,dn,SymState.regsPreserved (st := vgenBlock.res.st) rfl s p,?_,?_,?_⟩
  · change t.pc = if d+8=e then pc+16#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [vgenBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,h10,vstop_iff hb he]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4112#64 16#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · simp only [t,SymState.toState_getReg,vgenBlock.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
  · rw [show t = vgenBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [vgenBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h9,BitVec.add_zero,if_true]
  · apply region s p .x9 h9 (len:=8) nd
    intro kv hk
    simp only [vgenBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

/-- The round generator: rows `d ..` get x5 + (i+1) * (3 << 56). -/
theorem vgen_run (hc : CodeAt im pc vgenCode) : ∀ (n : Nat) {s : MachineState} {d : Nat},
    s.pc = pc → s.getReg .x9 = W d → s.getReg .x10 = W (d+8*(n+1)) → s.getReg .x11 = W rstep →
    d%8=0 → d+8*(n+1) ≤ MEMORY_BYTES →
    ∃ t, Steps im s (4*(n+1)) (4*(n+1)) t ∧ t.pc = pc + W 16 ∧ RegsPreserved [.x5,.x9] s t ∧
      t.getReg .x9 = W (d+8*(n+1)) ∧
      (∀ i < n+1, t.getMem (W (d+8*i)) = s.getReg .x5 + W ((i+1)*rstep)) ∧
      MemEqOutside [(d,d+8*(n+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  intro n
  induction n with
  | zero =>
    intro s d hp h9 h10 h11 hd hb
    obtain ⟨t,st,tp,t9,tr,t5,m0,tf⟩ := vgen_one hc hp h9 h10 hd (by omega) hb
    rw [if_pos (by omega)] at tp
    refine ⟨t,st,tp,tr,t9,?_,tf⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa [h11] using m0
  | succ n ih =>
    intro s d hp h9 h10 h11 hd hb
    obtain ⟨u,su,up,u9,ur,u5,m0,uf⟩ := vgen_one hc hp h9 h10 hd (by omega) hb
    rw [if_neg (by omega)] at up
    have u10 : u.getReg .x10 = W ((d+8)+8*(n+1)) := by
      rw [ur .x10 (by decide),h10,show d+8*(n+1+1) = (d+8)+8*(n+1) by omega]
    have u11 : u.getReg .x11 = W rstep := by rw [ur .x11 (by decide),h11]
    obtain ⟨t,ut,tp,tr,t9,tw,tf⟩ := ih up u9 u10 u11 (by omega) (by omega)
    have tf' := merge uf tf (by omega) (by omega)
    rw [show d+8+8*(n+1) = d+8*(n+1+1) by omega] at tf'
    refine ⟨t,?_,tp,?_,?_,?_,tf'⟩
    · rw [show 4*(n+1+1) = 4+4*(n+1) by omega]
      exact su.trans ut
    · intro r hr
      have h5 : r ≠ .x5 := fun e => hr (by simp [e])
      rw [tr r hr,ur r hr]
    · rw [t9,show d+8*(n+1+1) = (d+8)+8*(n+1) by omega]
    · rintro (_|i) hi
      · simp only [Nat.mul_zero,Nat.add_zero]
        rw [read_away tf (by omega) (by omega),m0,h11]
        simp
      · have v := tw i (by omega)
        rw [u5,h11,BitVec.add_assoc,W,W,bv_ofNat_add] at v
        rw [show d+8*(i+1) = (d+8)+8*i by omega,show (i+1+1)*rstep = rstep+(i+1)*rstep by ring]
        exact v

shrincs_block vfinBlock := symRun {} vfinCode 0x1000#64 5

/-- Row 14 from the stored part, then the arguments of the final clear. -/
theorem vfin_run {s : MachineState} (hc : CodeAt im pc vfinCode) (hp : s.pc = pc)
    (h8 : s.getReg .x8 = W 0xfffff8) (h9 : s.getReg .x9 = W 0xfffdb0) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ Args t 0x1000000 0xfffdb0 0x1000000 ∧
      t.getMem (W 0xfffda8) = s.getMem (W 0xfffff8) ∧ MemEqOutside [(0xfffda8,0xfffdb0)] s t := by
  have go := symRun_reloc vfinBlock rfl hc s hp (by
    simp only [Result.obligs,vfinBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h8,h9]
    decide)
  let p := vfinBlock.res.pc.eval s + (pc-0x1000#64)
  let t := vfinBlock.res.st.toState s p
  refine ⟨t,go,bv_reloc_pc0 _ 16,⟨?_,h9,?_⟩,?_,?_⟩
  · change s.getReg .x8 + 8#64 = _
    rw [h8]
    rfl
  · change s.getReg .x9 + 592#64 = _
    rw [h9]
    rfl
  · rw [show t = vfinBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [vfinBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h8,h9,BitVec.add_zero]
    rw [if_pos (by decide)]
  · apply SymState.memEqOutside s p
    intro kv hk q hq
    simp only [vfinBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have out := hq _ (List.mem_cons_self ..)
    rintro rfl
    subst hk
    simp only [Addr.eval,E.eval,BinOp.eval,h9] at out
    exact absurd out (by decide)

private def row (l : List Byte) (i : Nat) : Word := bytesToWordLE ((l.drop (8*i)).take 8)

theorem round_lo : ∀ i < 3, row (rounds.take 24) i = row rounds i := by decide +kernel
theorem round_gen : ∀ k < 11,
    row rounds (3+k) = row (rounds.take 24) 2 + W ((k+1)*rstep) := by decide +kernel
theorem round_top : row (rounds.drop 112) 0 = row rounds 14 := by decide +kernel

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
def bacc (acc : Word) (p : Nat) : Nat → Word
  | 0 => acc
  | n+1 => bacc ((acc <<< 8) ||| sbyte p) (p+1) n
def rowW (i : Nat) : Word := bytesToWordLE ((infoBlock.drop (8*i)).take 8)

theorem rows_ok : ∀ i < 72,
    (hdrW i = 15#64 ∧ 32 ≤ i ∧ rowW i = rowW (i-32)) ∨
    (hdrW i ≠ 15#64 ∧ hdr i ≤ 8 ∧ rowW i = bacc 0 (37 + voff i) (hdr i) ∧ 37 + voff i + hdr i ≤ 240) := by
  decide +kernel

theorem voff_end : 37 + voff 72 = 240 := by decide +kernel

theorem rpar : ∀ i < 72, ((W (0xfffa70 + 8*i) &&& 8#64) = 0#64) = (i % 2 = 0) := by decide +kernel

def rcost (i : Nat) : Nat :=
  (if i % 2 = 0 then 7 else 5) + (if hdrW i = 15#64 then 3 else 4 + 5 * hdr i) + 3
def rbill : Nat → Nat
  | 0 => 0
  | n+1 => rbill n + rcost n

theorem rbill_eq : rbill 72 = 1937 := by decide +kernel

theorem hdr_w : ∀ i < 72, hdrW i = W (hdr i) := by decide +kernel

theorem sbyte_read {s : MachineState} (ld : DataAt vinfoS 0xfffef0 s) {k : Nat} (hk : k < 240) :
    (s.getByte (W (0xfffef0 + k))).zeroExtend 64 = sbyte k := by
  rw [Lz.getByte_of_dataAt (D := 0xfffef0) (by decide) ld k (by rw [hvinfoS]; omega) (by omega)]
  unfold sbyte
  rw [List.getD_eq_getElem?_getD]

shrincs_block vdecArgsBlock := symRun {} vdecArgsCode 0x1000#64 3

theorem vdecArgs_run (h : CodeAt im pc vdecArgsCode) (hp : s.pc = pc)
    (r : Args s 0xfffef0 0xfffa70 0xfffcb0) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getReg .x14 = W 0xfffef0 ∧
      t.getReg .x8 = W (0xfffef0 + 37) ∧ t.getReg .x9 = W 0xfffa70 ∧ t.getReg .x10 = W 0xfffcb0 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc vdecArgsBlock rfl h s hp trivial
  refine ⟨_,step,bv_reloc_pc0 _ 8,?_,?_,r.dst,r.stop,fun _ => rfl⟩
  · change s.getReg .x8 = _
    rw [r.src]
  · change s.getReg .x8 + 37#64 = _
    rw [r.src]; rfl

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

/-- Fetch the header nibble of row `i` (7 steps on even rows, 5 on odd rows). -/
theorem rfetch (hc : CodeAt im pc vdecCode) (hp : s.pc = pc) (hi : i < 72)
    (r : RowRegs s i) (d : RowData s i) :
    ∃ u, Steps im s (if i % 2 = 0 then 7 else 5) (if i % 2 = 0 then 7 else 5) u ∧ u.pc = pc + 28 ∧
      u.getReg .x16 = hdrW i ∧ u.getReg .x6 = 15#64 ∧ u.getReg .x9 = W (0xfffa70 + 8*i) ∧
      u.getReg .x10 = W 0xfffcb0 ∧ u.getReg .x8 = W (0xfffef0 + (37 + voff i)) ∧
      u.getReg .x14 = W (0xfffef0 + (i+2)/2) ∧ (i % 2 = 0 → u.getReg .x15 = sbyte (i/2) >>> 4) ∧
      ∀ q, u.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run := symRun_reloc rparBlock rfl (CodeAt.sub hc 0 2 (by decide)) s
    (by rw [hp]; exact (BitVec.add_zero pc).symm) trivial
  let v := rparBlock.res.st.toState s (rparBlock.res.pc.eval s + ((pc + W (4*0)) - 0x1000#64))
  have pp := rpar i hi
  by_cases ev : i % 2 = 0
  · rw [if_pos ev]
    have z : (W (0xfffa70 + 8*i) &&& 8#64) = 0#64 := by rw [pp]; exact ev
    have pv : v.pc = pc + 8 := by
      change (if s.getReg .x9 &&& 8#64 != 0#64 then 4112#64 else 4104#64) +
        ((pc + W (4*0)) - 0x1000#64) = _
      rw [r.dst,z]
      simp only [bne_self_eq_false,Bool.false_eq_true,if_false]
      exact bv_reloc_off pc (W (4*0)) 4104#64 8#64 rfl
    have a0 : v.getReg .x14 + signExtend12 0#12 = W (0xfffef0 + i/2) := by
      change s.getReg .x14 + 0#64 = _
      rw [r.hp,BitVec.add_zero,show (i+1)/2 = i/2 by omega]
    have v0 : accessValid (v.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [a0]
      refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have one := Steps.of_lbu (rd := .x15) (rs1 := .x14) (off := 0#12)
      ((CodeAt.fetch_at hc 2 0x00074783#32 rfl v pv).trans rfl) v0
    have ldv : DataAt vinfoS 0xfffef0 v := fun j hj => d.ld j hj
    rw [a0,sbyte_read ldv (by omega)] at one
    let w := (v.setReg .x15 (sbyte (i/2))).setPC (v.pc+4#64)
    have pw : w.pc = pc + W (4*3) := by
      change v.pc + 4#64 = _
      rw [pv,BitVec.add_assoc]; rfl
    have two := symRun_reloc revenBlock rfl (CodeAt.sub hc 3 4 (by decide)) w pw trivial
    refine ⟨_,(run.trans one).trans two,?_,?_,rfl,?_,?_,?_,?_,?_,fun _ => rfl⟩
    · exact bv_reloc_off pc (W (4*3)) 4112#64 28#64 rfl
    · change sbyte (i/2) &&& 15#64 = _
      unfold hdrW
      rw [if_pos ev]
    · exact r.dst
    · exact r.stop
    · exact r.vp
    · change s.getReg .x14 + 1#64 = _
      rw [r.hp,show (i+1)/2 = i/2 by omega,show (i+2)/2 = i/2+1 by omega]
      exact bv_ofNat_add _ 1
    · intro _
      rfl
  · rw [if_neg ev]
    have z : (W (0xfffa70 + 8*i) &&& 8#64) ≠ 0#64 := fun e => ev (by rw [← pp]; exact e)
    have pv : v.pc = pc + W (4*4) := by
      change (if s.getReg .x9 &&& 8#64 != 0#64 then 4112#64 else 4104#64) +
        ((pc + W (4*0)) - 0x1000#64) = _
      rw [r.dst,if_pos (by simpa using z)]
      exact bv_reloc_off pc (W (4*0)) 4112#64 (W (4*4)) rfl
    have two := symRun_reloc roddBlock rfl (CodeAt.sub hc 4 3 (by decide)) v pv trivial
    refine ⟨_,run.trans two,?_,?_,rfl,r.dst,r.stop,r.vp,?_,(fun h => absurd h ev),fun _ => rfl⟩
    · exact bv_reloc_off pc (W (4*4)) 4108#64 28#64 rfl
    · change s.getReg .x15 &&& 15#64 = _
      rw [r.buf (by omega)]
      unfold hdrW
      rw [if_neg ev]
    · change s.getReg .x14 = _
      rw [r.hp,show (i+1)/2 = (i+2)/2 by omega]

/-- The byte loop: `n+1` bytes big-endian into x5. -/
theorem rbytes (hc : CodeAt im pc vdecCode) :
    ∀ (n : Nat) {s : MachineState} {p : Nat} {acc : Word},
      DataAt vinfoS 0xfffef0 s → s.pc = pc + 52 → s.getReg .x8 = W (0xfffef0 + p) →
      s.getReg .x12 = W (0xfffef0 + (p+n+1)) → s.getReg .x5 = acc → p+n+1 ≤ 240 →
      ∃ t, Steps im s (5*(n+1)) (5*(n+1)) t ∧ t.pc = pc + 72 ∧
        t.getReg .x5 = bacc acc p (n+1) ∧ t.getReg .x8 = W (0xfffef0 + (p+n+1)) ∧
        RegsPreserved [.x5,.x6,.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have one : ∀ {s : MachineState} {p n : Nat} {acc : Word},
      DataAt vinfoS 0xfffef0 s → s.pc = pc + 52 → s.getReg .x8 = W (0xfffef0 + p) →
      s.getReg .x12 = W (0xfffef0 + (p+n+1)) → s.getReg .x5 = acc → p+n+1 ≤ 240 →
      ∃ t, Steps im s 5 5 t ∧ t.pc = (if n = 0 then pc + 72 else pc + 52) ∧
        t.getReg .x5 = (acc <<< 8) ||| sbyte p ∧ t.getReg .x8 = W (0xfffef0 + (p+1)) ∧
        RegsPreserved [.x5,.x6,.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
    intro s p n acc ld hp h8 h12 h5 hb
    have a0 : s.getReg .x8 + signExtend12 0#12 = W (0xfffef0 + p) := by
      rw [h8]; exact BitVec.add_zero _
    have v0 : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [a0]
      refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have st1 := Steps.of_lbu (rd := .x6) (rs1 := .x8) (off := 0#12)
      ((CodeAt.fetch_at hc 13 0x00044303#32 rfl s (by rw [hp]; rfl)).trans rfl) v0
    rw [a0,sbyte_read ld (by omega)] at st1
    let w := (s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)
    have pw : w.pc = pc + W (4*14) := by
      change s.pc + 4#64 = _
      rw [hp,BitVec.add_assoc]; rfl
    have w5 : w.getReg .x5 = acc := by
      change ((s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)).getReg .x5 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      exact h5
    have w6 : w.getReg .x6 = sbyte p := by
      change ((s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)).getReg .x6 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ Reg.x0)]
    have w8 : w.getReg .x8 = W (0xfffef0 + p) := by
      change ((s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)).getReg .x8 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      exact h8
    have w12 : w.getReg .x12 = W (0xfffef0 + (p+n+1)) := by
      change ((s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)).getReg .x12 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      exact h12
    have two := symRun_reloc rbyteBlock rfl (CodeAt.sub hc 14 4 (by decide)) w pw trivial
    let t := rbyteBlock.res.st.toState w (rbyteBlock.res.pc.eval w + ((pc + W (4*14)) - 0x1000#64))
    have d8 : w.getReg .x8 + 1#64 = W (0xfffef0 + (p+1)) := by
      rw [w8,← Nat.add_assoc]; exact bv_ofNat_add _ 1
    have eq : W (0xfffef0 + (p+1)) = W (0xfffef0 + (p+n+1)) ↔ n = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    refine ⟨t,st1.trans two,?_,?_,d8,?_,fun _ => rfl⟩
    · change t.pc = _
      dsimp only [t,SymState.toState_pc]
      simp only [rbyteBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,d8,w12,eq]
      split_ifs
      · exact bv_reloc_off pc (W (4*14)) 4112#64 72#64 rfl
      · exact bv_reloc_off pc (W (4*14)) 4092#64 52#64 rfl
    · simp only [t,SymState.toState_getReg,rbyteBlock.res,RegFile.get,E.eval,BinOp.eval,w5,w6]
      rfl
    · intro r hr
      rw [(SymState.regsPreserved (clob := [.x5,.x8]) (st := rbyteBlock.res.st) rfl w _) r
        (fun m => hr (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
          rcases m with h | h <;> simp [h]))]
      change ((s.setReg .x6 (sbyte p)).setPC (s.pc + 4#64)).getReg r = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _
        (fun e => hr (by simp [e]))]
  intro n
  induction n with
  | zero =>
    intro s p acc ld hp h8 h12 h5 hb
    obtain ⟨t,st,pt,t5,t8,tr,tm⟩ := one (n := 0) ld hp h8 h12 h5 hb
    exact ⟨t,st,by simpa using pt,t5,t8,tr,tm⟩
  | succ n ih =>
    intro s p acc ld hp h8 h12 h5 hb
    obtain ⟨u,su,pu,u5,u8,ur,um⟩ := one (n := n+1) ld hp h8 h12 h5 hb
    rw [if_neg (by omega)] at pu
    have ldu : DataAt vinfoS 0xfffef0 u := fun j hj => (um _).trans (ld j hj)
    have u12 : u.getReg .x12 = W (0xfffef0 + ((p+1)+n+1)) := by
      rw [ur .x12 (by decide),h12,show p+(n+1)+1 = (p+1)+n+1 by omega]
    obtain ⟨t,st,pt,t5,t8,tr,tm⟩ := ih ldu pu u8 u12 u5 (by omega)
    refine ⟨t,?_,pt,?_,?_,?_,fun q => (tm q).trans (um q)⟩
    · rw [show 5*(n+1+1) = 5+5*(n+1) by omega]
      exact su.trans st
    · rw [t5]; rfl
    · rw [t8,show (p+1)+n+1 = p+(n+1)+1 by omega]
    · intro r hr
      rw [tr r hr,ur r hr]

/-- From the header test (pc+28) to the store (pc+72): the row value in x5. -/
theorem rmid (hc : CodeAt im pc vdecCode) (hp : s.pc = pc + 28) (hi : i < 72)
    (u16 : s.getReg .x16 = hdrW i) (u6 : s.getReg .x6 = 15#64)
    (u8 : s.getReg .x8 = W (0xfffef0 + (37 + voff i))) (u9 : s.getReg .x9 = W (0xfffa70 + 8*i))
    (wrote : ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = rowW j) (ld : DataAt vinfoS 0xfffef0 s) :
    ∃ v, Steps im s (if hdrW i = 15#64 then 3 else 4 + 5 * hdr i)
        (if hdrW i = 15#64 then 3 else 4 + 5 * hdr i) v ∧ v.pc = pc + 72 ∧
      v.getReg .x5 = rowW i ∧ v.getReg .x8 = W (0xfffef0 + (37 + voff (i+1))) ∧
      RegsPreserved [.x5,.x6,.x8,.x12] s v ∧ ∀ q, v.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pu' : s.pc = pc + W (4*7) := by rw [hp]; rfl
  have r1 := symRun_reloc rtBlock rfl (CodeAt.sub hc 7 1 (by decide)) s pu' trivial
  let u1 := rtBlock.res.st.toState s (rtBlock.res.pc.eval s + ((pc + W (4*7)) - 0x1000#64))
  have g1 : RegsPreserved [] s u1 := SymState.regsPreserved (st := rtBlock.res.st) rfl s _
  rcases rows_ok i hi with h | h
  · -- the row equals row i-32
    have q1 : u1.pc = pc + W (4*8) := by
      dsimp only [u1,SymState.toState_pc]
      simp only [rtBlock.res,E.eval,BinOp.eval,CmpOp.eval,u16,u6,h.1,bne_self_eq_false,
        Bool.false_eq_true,if_false]
      exact bv_reloc_off pc (W (4*7)) 4100#64 (W (4*8)) rfl
    have x9 : u1.getReg .x9 = W (0xfffa70 + 8*i) := (g1 .x9 (by decide)).trans u9
    have e : W (0xfffa70 + 8*i) = W (0xfffa70 + 8*(i-32)) + 256#64 := by
      rw [W,W,bv_ofNat_add]
      congr 1
      omega
    have add : u1.getReg .x9 + signExtend12 3840#12 = W (0xfffa70 + 8*(i-32)) := by
      rw [x9,show signExtend12 3840#12 = 0xffffffffffffff00#64 from rfl,e,BitVec.add_assoc,
        show (256#64 + 0xffffffffffffff00#64 : Word) = 0#64 by decide,BitVec.add_zero]
    have valid : accessValid (W (0xfffa70 + 8*(i-32))) 8 = true := by
      apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have fg : fetch im u1 = some (.base (.LD .x5 .x9 3840#12)) :=
      (CodeAt.fetch_at hc 8 0xf004b283#32 rfl u1 q1).trans rfl
    let u2 := (u1.setReg .x5 (u1.getMem (W (0xfffa70 + 8*(i-32))))).setPC (u1.pc + 4#64)
    have st2 : Steps im u1 1 1 u2 := by
      refine Steps.step fg ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,add,valid,if_true,u2]
      rfl
    have q2 : u2.pc = pc + W (4*9) := by
      change u1.pc + 4#64 = _
      rw [q1,BitVec.add_assoc]; rfl
    have r3 := symRun_reloc rjBlock rfl (CodeAt.sub hc 9 1 (by decide)) u2 q2 trivial
    let v := rjBlock.res.st.toState u2 (rjBlock.res.pc.eval u2 + ((pc + W (4*9)) - 0x1000#64))
    have g3 : RegsPreserved [] u2 v := SymState.regsPreserved (st := rjBlock.res.st) rfl u2 _
    have v5 : v.getReg .x5 = rowW i := by
      rw [g3 .x5 (by decide)]
      change ((u1.setReg .x5 _).setPC _).getReg .x5 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
      change s.getMem _ = _
      rw [wrote (i-32) (by omega),h.2.2]
    refine ⟨v,?_,?_,v5,?_,?_,fun _ => rfl⟩
    · rw [if_pos h.1]
      exact (r1.trans st2).trans r3
    · exact bv_reloc_off pc (W (4*9)) 4132#64 72#64 rfl
    · rw [g3 .x8 (by decide)]
      change ((u1.setReg .x5 _).setPC _).getReg .x8 = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        g1 .x8 (by decide),u8,voff,if_pos h.1,Nat.add_zero]
    · intro r hr
      rw [g3 r (by simp)]
      change ((u1.setReg .x5 _).setPC _).getReg r = _
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _
        (fun e => hr (by simp [e])),g1 r (by simp)]
  · -- a stored value of `hdr i` bytes
    have q1 : u1.pc = pc + W (4*10) := by
      dsimp only [u1,SymState.toState_pc]
      simp only [rtBlock.res,E.eval,BinOp.eval,CmpOp.eval,u16,u6,bne_iff_ne,ne_eq,h.1,
        not_false_eq_true,if_true]
      exact bv_reloc_off pc (W (4*7)) 4108#64 (W (4*10)) rfl
    have r2 := symRun_reloc rvarBlock rfl (CodeAt.sub hc 10 3 (by decide)) u1 q1 trivial
    let u2 := rvarBlock.res.st.toState u1 (rvarBlock.res.pc.eval u1 + ((pc + W (4*10)) - 0x1000#64))
    have g2 : RegsPreserved [.x5,.x12] u1 u2 := SymState.regsPreserved (st := rvarBlock.res.st) rfl u1 _
    have x8 : u1.getReg .x8 = W (0xfffef0 + (37 + voff i)) := (g1 .x8 (by decide)).trans u8
    have x16 : u1.getReg .x16 = W (hdr i) := (g1 .x16 (by decide)).trans (u16.trans (hdr_w i hi))
    have e12 : u1.getReg .x8 + u1.getReg .x16 = W (0xfffef0 + (37 + voff i + hdr i)) := by
      rw [x8,x16,bv_ofNat_add]
      congr 1
      omega
    have u212 : u2.getReg .x12 = W (0xfffef0 + (37 + voff i + hdr i)) := by
      rw [← e12]
      simp only [u2,SymState.toState_getReg,rvarBlock.res,RegFile.get,E.eval,BinOp.eval]
    have u25 : u2.getReg .x5 = 0#64 := by
      simp only [u2,SymState.toState_getReg,rvarBlock.res,RegFile.get,E.eval,BinOp.eval]
    have u28 : u2.getReg .x8 = W (0xfffef0 + (37 + voff i)) := (g2 .x8 (by decide)).trans x8
    have vo : voff (i+1) = voff i + hdr i := by rw [voff,if_neg h.1]
    have eqz : W (0xfffef0 + (37 + voff i)) = W (0xfffef0 + (37 + voff i + hdr i)) ↔ hdr i = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    have q2 : u2.pc = if hdr i = 0 then pc + 72 else pc + 52 := by
      dsimp only [u2,SymState.toState_pc]
      rw [x8,x16] at e12
      simp only [rvarBlock.res,E.eval,BinOp.eval,CmpOp.eval,x8,x16,e12,beq_iff_eq,eqz]
      split_ifs
      · exact bv_reloc_off pc (W (4*10)) 4128#64 72#64 rfl
      · exact bv_reloc_off pc (W (4*10)) 4108#64 52#64 rfl
    have gs : RegsPreserved [.x5,.x12] s u2 := fun r hr => (g2 r hr).trans (g1 r (by simp))
    by_cases z : hdr i = 0
    · rw [if_pos z] at q2
      refine ⟨u2,?_,q2,?_,?_,fun r hr => gs r (fun m => hr (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
          rcases m with h' | h' <;> simp [h'])),fun _ => rfl⟩
      · rw [if_neg h.1,z]
        exact r1.trans r2
      · rw [u25,h.2.2.1,z]; rfl
      · rw [u28,vo,z]
        rfl
    · obtain ⟨n,hn⟩ : ∃ n, hdr i = n+1 := ⟨hdr i - 1,by omega⟩
      rw [if_neg z] at q2
      have ld2 : DataAt vinfoS 0xfffef0 u2 := fun j hj => ld j hj
      obtain ⟨v,sv,pv,v5,v8,gv,mv⟩ := rbytes hc n (p := 37 + voff i) (acc := 0) ld2 q2 u28
        (by rw [u212,hn]; rfl) u25 (by have := h.2.2.2; omega)
      refine ⟨v,?_,pv,?_,?_,?_,fun q => (mv q)⟩
      · rw [if_neg h.1,hn,show 4 + 5*(n+1) = 4 + 5*(n+1) from rfl]
        exact (r1.trans r2).trans sv
      · rw [v5,h.2.2.1,hn]
      · rw [v8,vo,hn]; congr 1; omega
      · intro r hr
        rw [gv r (fun m => hr (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
          rcases m with h' | h' | h' <;> simp [h'])),gs r (fun m => hr (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
          rcases m with h' | h' <;> simp [h']))]

theorem rrow (hc : CodeAt im pc vdecCode) (hp : s.pc = pc) (hi : i < 72)
    (r : RowRegs s i) (d : RowData s i) :
    ∃ t, Steps im s (rcost i) (rcost i) t ∧
      t.pc = (if i+1 = 72 then pc + 84 else pc) ∧ RowRegs t (i+1) ∧ RowData t (i+1) ∧
      MemEqOutside [(0xfffa70,0xfffcb0)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,su,pu,u16,u6,u9,u10,u8,u14,u15,mu⟩ := rfetch hc hp hi r d
  have ldu : DataAt vinfoS 0xfffef0 u := fun j hj => (mu _).trans (d.ld j hj)
  have wu : ∀ j < i, u.getMem (W (0xfffa70 + 8*j)) = rowW j := fun j hj => (mu _).trans (d.wrote j hj)
  obtain ⟨v,sv,pv,v5,v8,gv,mv⟩ := rmid hc pu hi u16 u6 u8 u9 wu ldu
  have v9 : v.getReg .x9 = W (0xfffa70 + 8*i) := (gv .x9 (by decide)).trans u9
  have v10 : v.getReg .x10 = W 0xfffcb0 := (gv .x10 (by decide)).trans u10
  have pv' : v.pc = pc + W (4*18) := by rw [pv]; rfl
  have run := symRun_reloc rstBlock rfl (CodeAt.sub hc 18 3 (by decide)) v pv' (by
    simp only [Result.obligs,rstBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,v9,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let t := rstBlock.res.st.toState v (rstBlock.res.pc.eval v + ((pc + W (4*18)) - 0x1000#64))
  have gt : RegsPreserved [.x9] v t := SymState.regsPreserved (st := rstBlock.res.st) rfl v _
  have dn : v.getReg .x9 + 8#64 = W (0xfffa70 + 8*(i+1)) := by
    rw [v9,show 0xfffa70 + 8*(i+1) = 0xfffa70 + 8*i + 8 by omega]; exact bv_ofNat_add _ 8
  have eqe : W (0xfffa70 + 8*(i+1)) = W 0xfffcb0 ↔ i+1 = 72 := by
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have frame : MemEqOutside [(0xfffa70 + 8*i, 0xfffa70 + 8*i + 8)] v t := by
    apply region v _ .x9 v9 (len:=8) (by omega)
    intro kv hk
    simp only [rstBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩
  have wt : t.getMem (W (0xfffa70 + 8*i)) = rowW i := by
    rw [← v5]
    simp only [t,SymState.toState_getMem,rstBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,v9,
      BitVec.add_zero,if_true]
  refine ⟨t,?_,?_,⟨dn,(gt .x10 (by decide)).trans v10,(gt .x8 (by decide)).trans v8,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · unfold rcost
    exact (su.trans sv).trans run
  · dsimp only [t,SymState.toState_pc]
    simp only [rstBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,v10,eqe]
    split_ifs
    · exact bv_reloc_off pc (W (4*18)) 4108#64 84#64 rfl
    · exact (bv_reloc_off pc (W (4*18)) 4024#64 0#64 (by decide)).trans (BitVec.add_zero pc)
  · rw [gt .x14 (by decide),gv .x14 (by decide),u14]
  · intro h1
    rw [gt .x15 (by decide),gv .x15 (by decide),u15 (by omega),show (i+1)/2 = i/2 by omega]
  · intro j hj
    by_cases e : j = i
    · subst e; exact wt
    · rw [read_away frame (by omega) (.inl (by omega)),mv]
      exact wu j (by omega)
  · intro j hj
    rw [hvinfoS] at hj
    rw [read_away frame (by omega) (.inr (by omega)),mv]
    exact ldu j (by rw [hvinfoS]; omega)
  · intro q hq
    have b := hq (0xfffa70,0xfffcb0) (List.mem_singleton.mpr rfl)
    rw [frame q (by simp only [List.forall_mem_singleton]; omega),mv q,mu q]

theorem vdec_run (hc : CodeAt im pc vdecCode) (hp : s.pc = pc)
    (r : RowRegs s 0) (d : RowData s 0) :
    ∃ t, Steps im s 1937 1937 t ∧ t.pc = pc + 84 ∧
      Args t 0xffffe0 0xfffcb0 0xfffcb0 ∧ DataAt infoBlock 0xfffa70 t ∧
      MemEqOutside [(0xfffa70,0xfffcb0)] s t := by
  have loop : ∀ n ≤ 72, ∃ t, Steps im s (rbill n) (rbill n) t ∧
      t.pc = (if n = 72 then pc + 84 else pc) ∧ RowRegs t n ∧ RowData t n ∧
      MemEqOutside [(0xfffa70,0xfffcb0)] s t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨s,Steps.refl _,by simpa using hp,r,d,MemEqOutside.refl _ _⟩
    | succ n ih =>
      intro hn
      obtain ⟨u,su,pu,ru,du,mu⟩ := ih (by omega)
      rw [if_neg (by omega)] at pu
      obtain ⟨t,ut,pt,rt,dt,mt⟩ := rrow hc pu (by omega) ru du
      exact ⟨t,su.trans ut,pt,rt,dt,fun q hq => (mt q hq).trans (mu q hq)⟩
  obtain ⟨t,st,pt,rt,dt,mt⟩ := loop 72 le_rfl
  rw [rbill_eq] at st
  refine ⟨t,st,by simpa using pt,⟨?_,rt.dst,rt.stop⟩,?_,mt⟩
  · rw [rt.vp,voff_end]
  · intro j hj
    have hj' : j < 72 := by
      have : infoBlock.length = 576 := hmeta
      omega
    exact dt.wrote j hj'

private theorem vspread_val {s : MachineState} (c : Stream s 0xfffec0 vdivCells) (k : Nat)
    (hk : k < 12) :
    Op.value .spread s (0xfffeb8 + 4*k) = (vdivCells.getD k 0).zeroExtend 64 := by
  have v := c k (by rw [hvdiv]; exact hk)
  simp only [Op.value,show 0xfffeb8 + 4*k + 8 = 0xfffec0 + 4*k by omega,v]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [hvdiv]; exact hk),Option.getD_some]

/-- Restore the original tail from the verifier's 328-byte packed form (2,531 steps). -/
theorem vinstall (hc : CodeAt im pc vcode) (hp : s.pc = pc)
    (hx8 : s.getReg .x8 = W 0xfffeb8) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (ld : DataAt vpacked 0xfffeb8 s) :
    ∃ t, Steps im s 2531 2531 t ∧ t.pc = pc+264 ∧ DataAt layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0,0x1000000)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hR3 : (rounds.take 24).length = 24 := by decide +kernel
  have hR14 : (rounds.drop 112).length = 8 := by decide +kernel
  unfold vpacked at ld
  obtain ⟨l,x⟩ := DpBoot.split_data (b:=0xfffec0) ld (by rw [hlimit]) (by rw [hlimit])
  obtain ⟨d,y⟩ := DpBoot.split_data (b:=0xfffef0) x (by rw [hvdivs]) (by rw [hvdivs])
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xffffe0) y (by rw [hvinfoS]) (by rw [hvinfoS])
  unfold vrounds at z
  obtain ⟨zR,z14⟩ := DpBoot.split_data (b:=0xfffff8) z (by rw [hR3]) (by rw [hR3])
  have h := vplaced hc
  obtain ⟨s1,t1,p1,hx81,hx91,d1,f1⟩ := vfirst_run h.first hp hx8 hx9 l
  have d' := keep d f1 (by rw [hvdivs];decide) (by right;decide)
  obtain ⟨s1b,t1b,p1b,r1b,h11b,_,m1b⟩ := vdivsFillInit_run h.fillInit p1 hx81 hx91
  rw [BitVec.add_assoc] at p1b
  obtain ⟨s2,t2,p2,r2,h112,w2,f2,x2⟩ := vdivsFill_spread h.fillLoop 9 (s:=s1b) (a:=0xfffeb8) (d:=0xfff7c0)
    (m:=0xfff860) (e:=0xfffa70) p1b r1b h11b (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [if_neg (by decide)] at p2
  obtain ⟨s4,t4,p4,r4,h114,w4,f4⟩ := vdivsFill_fill h.fillLoop 32 (s:=s2) (a:=0xfffee0) (d:=0xfff860)
    (m:=0xfff860) p2 r2 h112 (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p4
  have x84 : s4.getReg .x8 = W 0xfffee0 := r4.src
  have x94 : s4.getReg .x9 = W 0xfffa70 := r4.dst
  obtain ⟨s5,t5,p5,r5,v50,v58,v60,v68,f5⟩ := vpatch_run h.patch p4 x84 x94
  rw [BitVec.add_assoc] at p5
  -- the stored cells, before the spread and before the patch
  have d1b : DataAt (serial vdivCells) 0xfffec0 s1b := fun i hi => (m1b _).trans (d' i hi)
  have c1 := (serial_iff vdivCells (a:=0xfffec0) (s:=s1b) (by decide) (by rw [hvdiv];decide)
    (by rw [hvdiv])).mp d1b
  have d4 : DataAt (serial vdivCells) 0xfffec0 s4 := by
    have d2 := keep d1b f2 (by rw [hvdivs];decide) (by right;decide)
    exact keep d2 f4 (by rw [hvdivs];decide) (by right;decide)
  have c4 := (serial_iff vdivCells (a:=0xfffec0) (s:=s4) (by decide) (by rw [hvdiv];decide)
    (by rw [hvdiv])).mp d4
  have r41 : read s4 0xfffee8 = vdivCells.getD 10 0 := c4 10 (by rw [hvdiv]; decide)
  have r42 : read s4 0xfffeec = vdivCells.getD 11 0 := c4 11 (by rw [hvdiv]; decide)
  have fillv : s2.getReg .x5 = (vdivCells.getD 9 0).zeroExtend 64 := by
    rw [x2]
    exact vspread_val c1 9 (by decide)
  have f45 : MemEqOutside [(0xfff860,0xfffa70)] s2 s5 := by
    intro q hq
    exact (f5 q (by simp only [List.forall_mem_singleton] at hq ⊢; omega)).trans (f4 q hq)
  -- the 43 divisor rows
  have d2 : DataAt (part 17) 0xfff7c0 s5 := by
    intro i hi
    rw [hwide] at hi
    rw [div_value i (by omega),vcell (i/2) (by omega)]
    have ad : 0xfff7c0+8*i = 0xfff7c0 + 16*(i/2) + 8*(i%2) := by omega
    by_cases lo : i/2 < 10
    · rw [read_away f45 (by omega) (by omega),ad]
      have v := w2 (i/2) lo (i%2) (by simp only [Op.pitch]; omega)
      simp only [Op.pitch,Op.inc] at v
      rw [v,vspread_val c1 (i/2) (by omega),vix,if_pos lo]
    · by_cases mid : i/2 < 41
      · rw [read_away f5 (by omega) (by omega)]
        obtain ⟨v0,v8⟩ := w4 (i/2-10) (by omega)
        rw [vix,if_neg lo,if_pos mid,← fillv]
        rcases Nat.mod_two_eq_zero_or_one i with e | e
        · rw [if_pos e,show 0xfff7c0+8*i = 0xfff860+16*(i/2-10) by omega]
          exact v0
        · rw [if_neg (by omega),show 0xfff7c0+8*i = 0xfff860+16*(i/2-10)+8 by omega]
          exact v8
      · have hi4 : i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact v50.trans (by rw [r41]; rfl)
        · exact v58.trans (w4 31 (by decide)).2
        · exact v60.trans (by rw [r42]; rfl)
        · exact v68.trans (w4 32 (by decide)).2
  have g2 : MemEqOutside [(0xfff7c0,0xfffa70)] s1 s5 :=
    merge (fun q hq => (f2 q hq).trans (m1b q)) f45 (by decide) (by decide)
  have h2 := merge f1 g2 (by decide) (by decide)
  -- the info block (Yukon Y6): the row stream decoder
  have mS := keep m h2 (by rw [hvinfoS];decide) (by right;decide)
  obtain ⟨sD,tD,pD,d14,d8,d9,d10,mD⟩ := vdecArgs_run h.decArgs p5 r5
  rw [BitVec.add_assoc] at pD
  obtain ⟨s6,tE,p6,r6,d3,fE⟩ := vdec_run h.dec pD ⟨d9,d10,d8,d14,fun h => absurd h (by decide)⟩
    ⟨fun _ h => absurd h (by omega),fun j hj => (mD _).trans (mS j hj)⟩
  rw [BitVec.add_assoc] at p6
  have f6 : MemEqOutside [(0xfffa70,0xfffcb0)] s5 s6 := fun q hq => (fE q hq).trans (mD q)
  have t6 := tD.trans tE
  obtain ⟨a4,u4,q4,b4,m4⟩ := vtoGap_run h.gapArgs p6 r6
  rw [BitVec.add_assoc] at q4
  have g3 := followed f6 m4
  have h3 := merge h2 g3 (by decide) (by decide)
  obtain ⟨s7,t7,p7,r7,w7,f7⟩ := repeat_run .clear h.gap 17
    (a:=0xffffe0) (d:=0xfffcb0) (e:=0xfffd38) q4 b4
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p7
  have d4' := clear_data w7
  obtain ⟨a5,u5,q5,b5,m5⟩ := vtoRound_run h.roundArgs p7 r7
  rw [BitVec.add_assoc] at q5
  have g4 := followed f7 m5
  have h4 := merge h3 g4 (by decide) (by decide)
  have zR' := keep zR h4 (by rw [hR3];decide) (by right;decide)
  have z14' := keep z14 h4 (by rw [hR14];decide) (by right;decide)
  -- rounds (Yukon Y3): rows 0..2, rows 3..14 from row 2, then row 14
  obtain ⟨s8,t8,p8,r8,w8,f8,x58⟩ := copy5 h.rows 2 (s:=a5) (a:=0xffffe0) (d:=0xfffd38) (e:=0xfffd50)
    q5 b5 (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p8
  have d5 := copy_data hR3 zR' w8
  obtain ⟨sg,tg,pg,rg,kg,xg5,mg⟩ := vgenArgs_run h.genArgs p8 r8
  rw [BitVec.add_assoc] at pg
  obtain ⟨sh,th,ph,gh,kh,wh,fh⟩ := vgen_run h.gen 11 (s:=sg) (d:=0xfffd50) pg rg.dst
    (by rw [rg.stop]) kg (by decide) (by decide)
  rw [BitVec.add_assoc] at ph
  have x8h : sh.getReg .x8 = W 0xfffff8 := by
    rw [gh .x8 (by decide),rg.src]
  obtain ⟨a6,u6,q6,b6,v14,f14⟩ := vfin_run h.fin ph x8h kh
  rw [BitVec.add_assoc] at q6
  have g5 : MemEqOutside [(0xfffd38,0xfffdb0)] a5 a6 := by
    intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact (f14 q (by simp only [List.forall_mem_singleton]; omega)).trans
      ((fh q (by simp only [List.forall_mem_singleton]; omega)).trans
        ((mg q).trans (f8 q (by simp only [List.forall_mem_singleton]; omega))))
  have h5 := merge h4 g5 (by decide) (by decide)
  obtain ⟨s9,t9,p9,r9,w9,f9⟩ := repeat_run .clear h.finalPad 74
    (a:=0x1000000) (d:=0xfffdb0) (e:=0x1000000) q6 b6
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p9
  have d6 := clear_data w9
  refine ⟨s9,Steps.trans t1 (Steps.trans t1b (Steps.trans t2 (Steps.trans t4 (Steps.trans t5
    (Steps.trans t6 (Steps.trans u4 (Steps.trans t7 (Steps.trans u5 (Steps.trans t8
    (Steps.trans tg (Steps.trans th (Steps.trans u6 t9)))))))))))),by rw [p9]; simp only [Op.cost, BitVec.add_assoc]; rfl,?_,
    merge h5 f9 (by decide) (by decide)⟩
  have d5' : DataAt rounds 0xfffd38 a6 := by
    intro i hi
    rw [hrnd] at hi
    have hm : MEMORY_BYTES = 2^24 := rfl
    by_cases i14 : i = 14
    · subst i14
      rw [v14,(fh _ (by decide)),mg,(f8 _ (by decide))]
      exact (z14' 0 (by rw [hR14]; decide)).trans round_top
    · have e14 : a6.getMem (W (0xfffd38+8*i)) = sh.getMem (W (0xfffd38+8*i)) :=
        read_away f14 (by omega) (by omega)
      rw [e14]
      by_cases lo : i < 3
      · rw [read_away fh (by omega) (by omega),mg]
        exact (d5 i (by rw [hR3]; omega)).trans (round_lo i lo)
      · rw [show 0xfffd38+8*i = 0xfffd50+8*(i-3) by omega,wh (i-3) (by omega),xg5,x58]
        have r2 := zR' 2 (by rw [hR3]; decide)
        simp only [Op.value] at r2 ⊢
        rw [r2]
        have g := round_gen (i-3) (by omega)
        simp only [row,show 3+(i-3) = i by omega] at g
        exact g.symm
  have z5 := keep d5' f9 (by rw [hrnd];decide) (by left;rw [hrnd])
  have y5 := joinData z5 d6 (by rw [hrnd]) (by rw [hrnd])
  have d4'' : DataAt (List.replicate 136 0) 0xfffcb0 a5 := fun i hi => (m5 _).trans (d4' i hi)
  have k4 := merge g5 f9 (by decide) (by decide)
  have z4 := keep d4'' k4 (by rw [List.length_replicate];decide) (by left;rw [List.length_replicate])
  have y4 := joinData z4 y5 (by rw [List.length_replicate]) (by rw [List.length_replicate])
  have d3' : DataAt infoBlock 0xfffa70 a4 := fun i hi => (m4 _).trans (d3 i hi)
  have k3 := merge g4 k4 (by decide) (by decide)
  have z3 := keep d3' k3 (by rw [hmeta];decide) (by left;rw [hmeta])
  have y3 := joinData z3 y4 (by rw [hmeta]) (by rw [hmeta])
  have k2 := merge g3 k3 (by decide) (by decide)
  have z2 := keep d2 k2 (by rw [hwide];decide) (by left;rw [hwide])
  have y2 := joinData z2 y3 (by rw [hwide]) (by rw [hwide])
  have k1 := merge g2 k2 (by decide) (by decide)
  have z1 := keep d1 k1 (by rw [htop];decide) (by left;rw [htop])
  have y1 := joinData z1 y2 (by rw [htop]) (by rw [htop])
  exact y1

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- Yukon Y1: the verifier's stored rank part (at 0xfffd48): masks, generator packet and its own
packed tail (twelve divisor cells). -/
def vsgCompact := masks ++ (CwGen.packet ++ Tail.vpacked)

/-- `lui x8,0x1000 ; addi x8,x8,-696`: x8 points at the masks (0xfffd48). -/
def vsgEntry : List (BitVec 32) := [0x01000437#32, 0xd4840413#32]

/-- The verifier's rank install: two entry words, PR 996's relocatable generator core, then the
verifier's tail unpacker. -/
def vsgCode := vsgEntry ++ (CwGen.coreCode ++ Tail.vcode)

theorem vsgCompact_len : vsgCompact.length = 696 := by
  rw [vsgCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.vlen]

theorem vsgCode_len : vsgCode.length = 151 := by
  rw [vsgCode,List.length_append,List.length_append,CwGen.coreCode_len,Tail.vcode_len]
  rfl

shrincs_block vsgEntryBlock := symRun {} vsgEntry 0x1000#64 3

/-- Restore the original fixed tail from the verifier's compact part at 0xfffd48. -/
theorem vsg_install (hc : CodeAt im pc vsgCode) (hp : s.pc = pc)
    (d : DataAt vsgCompact 0xfffd48 s) :
    ∃ t, Steps im s 25922 25922 t ∧ t.pc = pc+604 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have he : CodeAt im pc vsgEntry := by
    have h := CodeAt.sub hc 0 2 (by rw [vsgCode_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have hcore : CodeAt im (pc+8) CwGen.coreCode := CodeAt.sub hc 2 83 (by rw [vsgCode_len]; decide)
  have htail : CodeAt im (pc+340) Tail.vcode := CodeAt.sub hc 85 66 (by rw [vsgCode_len])
  rw [vsgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffd58) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffeb8) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  have e1 := symRun_reloc vsgEntryBlock rfl he s hp trivial
  let p := vsgEntryBlock.res.pc.eval s + (pc-0x1000#64)
  let u := vsgEntryBlock.res.st.toState s p
  have up : u.pc = pc+8 := bv_reloc_pc0 _ 8
  have u8 : u.getReg .x8 = W (0xfffd58 - 16) := rfl
  have um : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have m' : DataAt (part 6) (0xfffd58 - 16) u := fun i hi => (um _).trans (m i hi)
  have x' : DataAt CwGen.packet 0xfffd58 u := fun i hi => (um _).trans (x i hi)
  have y' : DataAt Tail.vpacked 0xfffeb8 u := fun i hi => (um _).trans (y i hi)
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ :=
    CwGen.cw_install_core hcore up (by decide) (by decide) (by decide) u8 m' x'
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y' ft (by rw [Tail.vlen];decide) (by right;decide)
  have tp' : t.pc = pc+340 := by rw [tp,BitVec.add_assoc]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.vinstall htail tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v,(e1.trans st).trans tv,?_,joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),?_⟩
  · rw [vp,BitVec.add_assoc]
    rfl
  · exact fun q hq => (Tail.merge ft vf (by decide) (by decide) q hq).trans (um q)

end ShrincsGolfCandidate.S2769.Machine.RankBoot
