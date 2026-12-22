-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): the rank install and the tail unpacker move up 2 words; `j 0x10a0`, `j` to the fold and the patch jump re-encoded
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `vcode` 24 words (`hopSCode`); `vearlyCode` at 0x2cdc, `vlateCode` at 0x2ffc; `hop_run`; `vinstall` 2,496 steps
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21f0 behind `j 0x21f0`; idea: RKursatV, submission 0ba8e4cd): `vcode` 41 words (`hopFCode`), `vendCode` at 0x21f0, `vfinHop_run`; `vinstall` 2,494 steps
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fd4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): `vcode` (47 words) and `vmidCode` (12 words at 0x1fd4); `VHere`, `vplaced`, `vinstall`, `vsg_install`
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the tail unpacker (59 words) starts with `j 0x10a0`; its head runs in the entry block's skipped moves (`vheadHop_run`, 7 steps); `vinstall` 2,493 steps; `vsg_install` 25,884 steps; the patched-constant approach follows RKursatV, submission b9562a43.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the tail unpacker (63 words) jumps to its patch block at 0x13f8 and back through 0x1474 (`vhop_run`, 11 steps); `vinstall` 2,491 steps; `vsg_install` 25,882 steps; the patched-constant approach follows RKursatV, submission b9562a43.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): the verifier's tail unpacker (Y1..Y3 section) decodes the info rows from a header/byte stream: `rfetch`, `rmid`, `rbytes`, `rrow`, `vdec_run` (1,937 steps); `Tail.vinstall` 2,488 steps, `vsgCompact` at 0xfffd48 (696 bytes), `vsg_install` 25,879 steps; imports Lz for its byte reads; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): the verifier's tail unpacker (Y1/Y2 section) stores round rows 0, 1, 2 and 14: `copy5`, `vgen_run`, `vfin_run`, `Tail.vinstall` 900 steps, `vsgCompact` at 0xfffc78 (904 bytes), `vsg_install` 24,291 steps; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): the verifier's tail unpacker (Y1 section) stores info rows 0..31 and 48..71: back copy (`vback_run`), row fix (`vfix_run`), `Tail.vinstall` 906 steps, `vsgCompact` at 0xfffc20 (992 bytes), `vsg_install` 24,297 steps; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): appended the verifier's own tail unpacker (`Tail.vcode`, `Tail.vinstall`, 915 steps) and rank install (`vsgCompact` at 0xfffba0, `vsgCode`, `vsg_install`, 24,306 steps through PR 996's `CwGen.cw_install_core`); the signer's definitions are unchanged; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `sg_install_split`: the generator loop and its jump back sit in dead runtime words at 0x1f90/0x20ac (were 0x74cc/0x75e8); the jumps 0x529c -> 0x1f90 and 0x20ac -> 0x52d8 are re-encoded.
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

def sgCompact := masks ++ (CwGen.packet ++ Tail.packed)

theorem sgCompact_len : sgCompact.length = 1248 := by
  rw [sgCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]

theorem cw_ranks : serial CwGen.expectedCells = ranks := by
  rw [CwGen.expected_serial_eq,ranks_parts]
  rfl

private theorem jump0 {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

theorem sg_install_split (hE : CodeAt im 0x4f8c (CwGen.sl 0 13)) (hjA : CodeAt im 0x4fc0 [0xfd1fc06f#32])
    (hL : CodeAt im 0x1f90 (CwGen.sl 13 71)) (hjB : CodeAt im 0x20ac [0x7450206f#32])
    (hF : CodeAt im 0x4ff0 (CwGen.sl 84 1)) (ht : CodeAt im 0x4ff4 Tail.code) (hp : s.pc = 0x4f8c)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24369 24369 t ∧ t.pc = 0x5074 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have djA : decodeInstruction 0xfd1fc06f#32 = some (.base (.JAL .x0 2084816#21)) := rfl
  have djB : decodeInstruction 0x7450206f#32 = some (.base (.JAL .x0 12100#21)) := rfl
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install_split (pcB := 0x1f5c) (pcF := 0x4ff0) hE
    (fun u hu => jump0 ((CodeAt.fetch_at hjA 0 0xfd1fc06f#32 rfl u hu).trans djA) (by rw [hu]; rfl))
    hL
    (fun u hu => jump0 ((CodeAt.fetch_at hjB 0 0x7450206f#32 rfl u hu).trans djB) (by rw [hu]; rfl))
    hF hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tp' : t.pc = 0x4ff4 := by rw [tp]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install ht tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,by rw [vp]; rfl,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot

/-! ## Yukon P6b / V-RODEC: placed Rodec verifier suffix decoder

Idea: jackylee0424, submission 01563469; placed into our existing verifier holes (`headH` at 0x1090,
`vmidCode` at 0x1f48, `patchA` at 0x13cc, `patchB` at 0x1448, `vlateCode` at 0x2b74, `vendCode` at
0x215c, `vearlyCode` = `CwGen.vearlySplit` at 0x2900). The rank generator finishes directly at
`0x1090` with `x11 = 0xfffe98`, `x9 = 0xfff7b0`, eliminating the old 24-word `Tail.vcode`. -/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def headH : List (BitVec 32) :=
  [0x0005b283#32, 0x0054b023#32, 0x01048493#32, 0x0a048513#32, 0x00300613#32, 0x6a50006f#32]
def vmidCode : List (BitVec 32) :=
  [0x03861613#32, 0x0085e283#32, 0x0054b023#32, 0x00458593#32, 0x01048493#32, 0xfea498e3#32,
   0x21048513#32, 0x0054b023#32, 0x01048493#32, 0xfea49ce3#32, 0xc5cff06f#32, 0x00000013#32]
def patchA : List (BitVec 32) :=
  [0x0085e283#32, 0x00c5e303#32, 0xfe54b023#32, 0xfe64b823#32, 0x01058593#32, 0x34048513#32, 0x7900106f#32]
def patchB : List (BitVec 32) := [0x00c282b3#32, 0x5110006f#32]
def vlateCode : List (BitVec 32) :=
  [0x00000293#32, 0x00058303#32, 0x00158593#32, 0x00729293#32, 0x006282b3#32, 0xfe0358e3#32,
   0x05c28293#32, 0xdc62e663#32, 0x00329313#32, 0x00648333#32, 0x00128393#32, 0x00033283#32,
   0xda039c63#32, 0x8a1fe06f#32]
def vendCode : List (BitVec 32) :=
  [0x0054b023#32, 0x00848493#32, 0x20a498e3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32]
abbrev vearlyCode : List (BitVec 32) := CwGen.vearlySplit

def vdivCells : List (BitVec 32) := divCells.take 10 ++ (divCells.drop 41).take 2
def rodecStream : List Byte := [0xad#8,0x04#8,0xa4#8,0xa4#8,0xb9#8,0xda#8,0x03#8,0xdf#8,0x02#8,0x70#8,0x84#8,0xa5#8,0x15#8,0x65#8,0x37#8,0x73#8,0xc4#8,0x05#8,0x53#8,0x73#8,0x73#8,0x00#8,0x6b#8,0x1a#8,0x38#8,0xe1#8,0x2e#8,0x7e#8,0x41#8,0x5e#8,0x7c#8,0x10#8,0xca#8,0x01#8,0x2e#8,0x2b#8,0x52#8,0x0a#8,0x21#8,0x55#8,0x7a#8,0x35#8,0xba#8,0x07#8,0x7f#8,0x03#8,0xb4#8,0x98#8,0x4c#8,0x84#8,0x35#8,0x7f#8,0x6c#8,0x76#8,0x00#8,0x07#8,0x7f#8,0x03#8,0xac#8,0xae#8,0x08#8,0x84#8,0xad#8,0xba#8,0xcf#8,0x03#8,0xb2#8,0x03#8,0x3b#8,0xdb#8,0xa6#8,0x1a#8,0x23#8,0x3d#8,0x18#8,0xd9#8,0x01#8,0x39#8,0x25#8,0x6b#8,0x1e#8,0x7f#8,0x68#8,0x39#8,0x00#8,0xab#8,0x26#8,0x7c#8,0x01#8,0x68#8,0x47#8,0x4c#8,0xe8#8,0x01#8,0x52#8,0x1c#8,0x06#8,0x1b#8,0x0b#8,0x1c#8,0x7f#8,0x3e#8,0x98#8,0x04#8,0x62#8,0x00#8,0x07#8,0x7e#8,0x03#8,0xdc#8,0x07#8,0xe4#8,0x51#8,0xa4#8,0x2a#8,0x7f#8,0x5b#8,0x56#8,0x00#8,0x07#8,0x7d#8,0x76#8,0xc4#8,0xad#8,0x90#8,0xb7#8,0xb9#8,0xda#8,0x84#8,0x84#8,0xa5#8,0x84#8,0x84#8,0x84#8,0x84#8,0x84#8,0x98#8,0x56#8,0xe4#8,0x84#8,0xad#8,0x03#8,0xc0#8,0xc0#8,0xba#8,0xcf#8,0x84#8,0x03#8,0x2f#8,0x87#8,0xa4#8,0x19#8,0x43#8,0x3d#8,0x21#8,0x9d#8,0x01#8,0x3b#8,0x26#8,0x40#8,0x31#8,0x18#8,0x12#8,0x77#8,0x69#8,0xb5#8,0x28#8,0x0e#8,0x46#8,0x04#8,0x10#8,0x60#8,0xf3#8,0x01#8,0x4c#8,0x1c#8,0x10#8,0x4d#8,0x3c#8,0x22#8,0x5b#8,0x01#8,0x90#8,0x07#8,0x7d#8,0x5d#8,0xd4#8,0x02#8,0xdc#8,0x5c#8,0x84#8,0x84#8,0x07#8,0x7f#8,0x7f#8,0x64#8,0x73#8,0xb1#8,0x3f#8,0x7d#8,0x34#8,0x2c#8,0x5d#8,0x27#8,0x5d#8,0xa7#8,0x51#8,0x79#8,0x93#8,0x3e#8,0x41#8,0x6e#8,0x60#8,0x3b#8,0x74#8,0xa5#8,0x04#8,0x0c#8,0xb9#8,0x33#8,0x16#8,0x0c#8,0x1d#8,0x89#8,0x06#8,0x65#8,0xa9#8,0x01#8,0x7f#8,0x7f#8,0x72#8,0x1a#8,0x0b#8,0x08#8,0x5e#8,0x10#8,0xb9#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0xa4#8,0x01#8,0x00#8,0x00#8,0x00#8,0x40#8,0x40#8,0x20#8,0x0c#8,0xa8#8,0x05#8,0x00#8,0x00#8,0x00#8,0x40#8,0x28#8,0x1c#8,0x0c#8,0xaa#8,0x09#8,0x00#8,0x00#8,0x00#8,0x30#8,0x00#8,0x18#8,0x10#8,0xac#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0xa3#8,0x2d#8,0x00#8,0x00#8,0x00#8,0x30#8,0x00#8,0x44#8,0x18#8,0xad#8]

def vpacked := limit ++ (serial vdivCells ++ rodecStream)

theorem hvdiv : vdivCells.length = 12 := by decide +kernel
theorem hvdivs : (serial vdivCells).length = 48 := by rw [size, hvdiv]
theorem hrodec : rodecStream.length = 301 := by decide +kernel
theorem vlen : vpacked.length = 357 := by
  simp only [vpacked, List.length_append, hlimit, hvdivs, hrodec]

def vix (k : Nat) : Nat := if k < 10 then k else if k < 41 then 9 else k - 31
theorem vcell : ∀ k < 43, divCells.getD k 0 = vdivCells.getD (vix k) 0 := by decide +kernel

def ZeroHi (s : MachineState) : Prop := ∀ i < 44, s.getMem (W (0xfff7b8 + 16 * i)) = 0#64

private theorem vstop_iff {d e : Nat} (h : d ≤ e) (h' : e ≤ MEMORY_BYTES) : W d = W e ↔ d = e := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  rw [← BitVec.toNat_inj, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]

private theorem step_lb {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LB rd rs off))) {a : Nat}
    (haddr : s.getReg rs + signExtend12 off = W a) (hz : a + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getByte (W a)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 1 = true :=
    accessValid_of_nat _ 1 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega) (Nat.mod_one _)
  have hs : ordinaryStep s (.base (.LB rd rs off)) =
      some ((s.setReg rd ((s.getByte (W a)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, haddr, acc]
  exact Steps.step hf hs (Steps.refl _)

private theorem step_lwu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LWU rd rs off))) {a : Nat}
    (haddr : s.getReg rs + signExtend12 off = W a) (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((read s a).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 4 = true :=
    accessValid_of_nat _ 4 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; exact ha)
  have hs : ordinaryStep s (.base (.LWU rd rs off)) =
      some ((s.setReg rd ((read s a).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, haddr, acc, read]
  exact Steps.step hf hs (Steps.refl _)

shrincs_block bVHead := symRun {} headH 0x1090#64 7
shrincs_block bVShl := symRun {} (vmidCode.take 1) 0x1f48#64 2
shrincs_block bVSpread := symRun {} ((vmidCode.drop 2).take 4) 0x1f50#64 5
shrincs_block bVFillArg := symRun {} ((vmidCode.drop 6).take 1) 0x1f60#64 2
shrincs_block bVFill := symRun {} ((vmidCode.drop 7).take 3) 0x1f64#64 4
shrincs_block bVMidJ := symRun {} ((vmidCode.drop 10).take 1) 0x1f70#64 2
shrincs_block bVPatchA := symRun {} (patchA.drop 2) 0x13d4#64 6
shrincs_block bRInit := symRun {} (vlateCode.take 1) 0x2b74#64 2
shrincs_block bRStep := symRun {} ((vlateCode.drop 2).take 4) 0x2b7c#64 5
shrincs_block bRChk := symRun {} ((vlateCode.drop 6).take 2) 0x2b8c#64 3
shrincs_block bRCopy := symRun {} ((vlateCode.drop 8).take 5) 0x2b94#64 6
shrincs_block bRJmpB := symRun {} (vlateCode.drop 13) 0x2ba8#64 2
shrincs_block bRPatchB := symRun {} patchB 0x1448#64 3
shrincs_block bRStore := symRun {} (vendCode.take 3) 0x215c#64 4
shrincs_block bVClearArg := symRun {} ((vendCode.drop 3).take 1) 0x2168#64 2

private theorem rodec_extract : ∀ p < 301,
    extractByte (bytesToWordLE ((rodecStream.drop (8 * (p / 8))).take 8)) (p % 8) =
      rodecStream.getD p 0#8 := by decide +kernel

private theorem rodec_getByte {s : MachineState} (h : DataAt rodecStream 0xfffed0 s) {p : Nat} (hp : p < 301) :
    s.getByte (W (0xfffed0 + p)) = rodecStream.getD p 0#8 := by
  have h1 := getByte_aligned_eq s (W 0xfffed0) (by decide) (p / 8) (p % 8) (Nat.mod_lt _ (by decide)) (by
    change 0xfffed0 + 8 * (p / 8) + p % 8 < 2 ^ 64; omega)
  have haddr : BitVec.ofNat 64 ((W 0xfffed0).toNat + (8 * (p / 8) + p % 8)) = W (0xfffed0 + p) := by
    simp only [W]; congr 1; change 0xfffed0 + (8 * (p / 8) + p % 8) = 0xfffed0 + p; omega
  have hbase : W 0xfffed0 + BitVec.ofNat 64 (8 * (p / 8)) = W (0xfffed0 + 8 * (p / 8)) := by
    simp only [W, BitVec.ofNat_add]
  rw [haddr, hbase] at h1
  rw [h1, h (p / 8) (by rw [hrodec]; omega), rodec_extract p hp]

private theorem vhead_run {im : Image} {s : MachineState}
    (hH : CodeAt im 0x1090#64 headH) (hp : s.pc = 0x1090#64)
    (hx11 : s.getReg .x11 = W 0xfffe98) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (hl : DataAt limit 0xfffe98 s) (hzh : ZeroHi s) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x1f48#64 ∧
      t.getReg .x11 = W 0xfffe98 ∧ t.getReg .x9 = W 0xfff7c0 ∧
      t.getReg .x10 = W 0xfff860 ∧ t.getReg .x12 = 3#64 ∧
      DataAt (part 16) 0xfff7b0 t ∧ MemEqOutside [(0xfff7b0, 0xfff7c0)] s t ∧
      (∀ i < 43, t.getMem (W (0xfff7c8 + 16 * i)) = 0#64) := by
  have st := symRun_sound bVHead hH s hp (by
    simp only [Result.obligs, bVHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx11, hx9]; decide)
  let t := bVHead.res.toState s
  have hfr : MemEqOutside [(0xfff7b0, 0xfff7c0)] s t := by
    intro q hq
    have hout := hq _ (List.mem_singleton.mpr rfl)
    simp only [t, Result.toState_getMem, bVHead.res, memEval, Addr.eval, E.eval, hx9, BitVec.add_zero]
    rw [if_neg]; intro e; rw [e] at hout; revert hout; decide
  refine ⟨t, st, rfl, hx11, by change s.getReg .x9 + 16#64 = _; rw [hx9]; rfl,
    by simp only [t, Result.toState, SymState.toState_getReg, bVHead.res, RegFile.get, E.eval, BinOp.eval, hx9]; rfl, rfl, ?_, hfr, ?_⟩
  · intro i hi
    rw [htop] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 := hl 0 (by rw [hlimit]; decide)
      simp only [t, Result.toState_getMem, bVHead.res, memEval, Addr.eval, E.eval, hx9, hx11,
        BitVec.add_zero, ↓reduceIte]
      exact h0
    · have h1 : t.getMem (W 0xfff7b8) = s.getMem (W 0xfff7b8) := by
        simp only [t, Result.toState_getMem, bVHead.res, memEval, Addr.eval, E.eval, hx9, BitVec.add_zero]
        rw [if_neg (by decide)]
      exact h1.trans ((hzh 0 (by decide)).trans (by decide))
  · intro i hi
    exact (hfr (W (0xfff7c8 + 16 * i)) (by
      simp only [List.forall_mem_singleton]
      rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (by simpa [show 0xfff7b8 + 16 * (i + 1) = 0xfff7c8 + 16 * i by omega] using hzh (i + 1) (by omega))

private theorem vspread_one {im : Image} {s : MachineState} {a d e : Nat}
    (hc : CodeAt im 0x1f4c#64 ((vmidCode.drop 1).take 5)) (hp : s.pc = 0x1f4c#64)
    (h11 : s.getReg .x11 = W a) (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W e)
    (ha : a % 4 = 0) (ha2 : a + 12 ≤ MEMORY_BYTES) (hd : d % 8 = 0) (hb : d + 16 ≤ e)
    (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if d + 16 = e then 0x1f60#64 else 0x1f4c#64) ∧
      t.getReg .x11 = W (a + 4) ∧ t.getReg .x9 = W (d + 16) ∧ t.getReg .x10 = W e ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x5 = (read s (a + 8)).zeroExtend 64 ∧
      t.getMem (W d) = (read s (a + 8)).zeroExtend 64 ∧
      (∀ q, q ≠ W d → t.getMem q = s.getMem q) ∧ MemEqOutside [(d, d + 16)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hf : fetch im s = some (.base (.LWU .x5 .x11 8#12)) :=
    (CodeAt.fetch_at hc 0 0x0085e283#32 rfl s (by simpa [BitVec.add_zero] using hp)).trans rfl
  have s1 := step_lwu hf (a := a + 8) (by rw [h11, show signExtend12 8#12 = 8#64 from rfl, W, W, BitVec.ofNat_add])
    (by omega) (by omega)
  let u := (s.setReg .x5 ((read s (a + 8)).zeroExtend 64)).setPC (s.pc + 4#64)
  have hup : u.pc = 0x1f50#64 := by simp only [u, hp]; rfl
  have hu5 : u.getReg .x5 = (read s (a + 8)).zeroExtend 64 := by
    simp only [u, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ .x0)]
  have hu9 : u.getReg .x9 = W d := h9
  have hu10 : u.getReg .x10 = W e := h10
  have hu11 : u.getReg .x11 = W a := h11
  have hu12 : u.getReg .x12 = s.getReg .x12 := rfl
  have hc2 : CodeAt im 0x1f50#64 ((vmidCode.drop 2).take 4) := by
    have h := CodeAt.sub hc 1 4 (by decide)
    rw [show (((vmidCode.drop 1).take 5).drop 1).take 4 = (vmidCode.drop 2).take 4 by decide] at h
    exact h
  have s2 := symRun_sound bVSpread hc2 u hup (by
    simp only [Result.obligs, bVSpread.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; exact hd))
  let t := bVSpread.res.toState u
  have hdn : u.getReg .x9 + 16#64 = W (d + 16) := by rw [hu9, W, W, BitVec.ofNat_add]
  have hmem : ∀ q, t.getMem q = if q = W d then (read s (a + 8)).zeroExtend 64 else s.getMem q := fun q => by
    simp only [t, Result.toState_getMem, bVSpread.res, memEval, Addr.eval, E.eval, hu9, hu5, BitVec.add_zero]; rfl
  refine ⟨t, s1.trans s2, ?_, by change u.getReg .x11 + 4#64 = _; rw [hu11, W, W, BitVec.ofNat_add], hdn, hu10, hu12,
    hu5, by rw [hmem, if_pos rfl], fun q hq => by rw [hmem, if_neg hq], ?_⟩
  · change (if (u.getReg .x9 + 16#64 != u.getReg .x10) = true then 0x1f4c#64 else 0x1f60#64) = _
    simp only [hdn, hu10, bne_iff_ne, ne_eq, vstop_iff hb he]
    split_ifs <;> rfl
  · intro q hq
    have hout := hq _ (List.mem_singleton.mpr rfl)
    rw [hmem, if_neg]; intro e; rw [e, W, bv_ofNat_toNat_of_lt (by omega)] at hout; omega

private theorem vspread_run {im : Image} (hc : CodeAt im 0x1f4c#64 ((vmidCode.drop 1).take 5)) :
    ∀ n {s : MachineState} {a d : Nat}, s.pc = 0x1f4c#64 →
      s.getReg .x11 = W a → s.getReg .x9 = W d → s.getReg .x10 = W (d + 16 * (n + 1)) →
      a % 4 = 0 → a + 4 * (n + 1) + 8 ≤ MEMORY_BYTES → d % 8 = 0 →
      d + 16 * (n + 1) ≤ MEMORY_BYTES → d + 16 * (n + 1) ≤ a →
      ∃ t, Steps im s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = 0x1f60#64 ∧
        t.getReg .x11 = W (a + 4 * (n + 1)) ∧ t.getReg .x9 = W (d + 16 * (n + 1)) ∧
        t.getReg .x10 = W (d + 16 * (n + 1)) ∧ t.getReg .x12 = s.getReg .x12 ∧
        t.getReg .x5 = (read s (a + 8 + 4 * n)).zeroExtend 64 ∧
        (∀ i < n + 1, t.getMem (W (d + 16 * i)) = (read s (a + 8 + 4 * i)).zeroExtend 64 ∧
          t.getMem (W (d + 16 * i + 8)) = s.getMem (W (d + 16 * i + 8))) ∧
        MemEqOutside [(d, d + 16 * (n + 1))] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro n
  induction n with
  | zero =>
    intro s a d hp h11 h9 h10 ha ha2 hd hb hsep
    obtain ⟨t, st, tp, t11, t9, t10, t12, t5, tm0, tmn, tfr⟩ :=
      vspread_one hc hp h11 h9 h10 ha (by omega) hd (by omega) hb
    rw [if_pos (by omega)] at tp
    refine ⟨t, st, tp, t11, t9, t10, t12, by simpa using t5, fun i hi => ?_, by simpa using tfr⟩
    obtain rfl : i = 0 := by omega
    refine ⟨by simpa using tm0, tmn _ (fun e => by
      have := congrArg BitVec.toNat e
      rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)⟩
  | succ n ih =>
    intro s a d hp h11 h9 h10 ha ha2 hd hb hsep
    obtain ⟨u, su, up, u11, u9, u10, u12, _, um0, umn, ufr⟩ :=
      vspread_one hc hp h11 h9 h10 ha (by omega) hd (by omega) hb
    rw [if_neg (by omega)] at up
    have u10' : u.getReg .x10 = W ((d + 16) + 16 * (n + 1)) := by
      rw [u10, show d + 16 * (n + 1 + 1) = (d + 16) + 16 * (n + 1) by omega]
    obtain ⟨t, ut, tp, t11, t9, t10, t12, t5, tw, tfr⟩ :=
      ih up u11 u9 u10' (by omega) (by omega) (by omega) (by omega) (by omega)
    have hread (j : Nat) (hj : j ≤ n + 1) : read u (a + 4 + 8 + 4 * j) = read s (a + 8 + 4 * (j + 1)) := by
      have heq : a + 4 + 8 + 4 * j = a + 8 + 4 * (j + 1) := by omega
      rw [heq]; unfold read MachineState.getWord32
      congr 1; apply ufr
      simp only [List.forall_mem_singleton, alignToDword_toNat]
      rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega
    have tfr' := merge ufr tfr (by omega) (by omega)
    rw [show d + 16 + 16 * (n + 1) = d + 16 * (n + 1 + 1) by omega] at tfr'
    refine ⟨t, by rw [show 5 * (n + 1 + 1) = 5 + 5 * (n + 1) by omega]; exact su.trans ut, tp,
      by rw [t11, show a + 4 + 4 * (n + 1) = a + 4 * (n + 1 + 1) by omega],
      by rw [t9, show d + 16 + 16 * (n + 1) = d + 16 * (n + 1 + 1) by omega],
      by rw [t10, show d + 16 + 16 * (n + 1) = d + 16 * (n + 1 + 1) by omega],
      t12.trans u12, by rw [t5, hread n (by omega)], ?_, tfr'⟩
    rintro (_ | i) hi
    · simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨(read_away tfr (by omega) (by omega)).trans um0,
        (read_away tfr (by omega) (by omega)).trans (umn _ (fun e => by
          have := congrArg BitVec.toNat e
          rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega))⟩
    · obtain ⟨v0, v8⟩ := tw i (by omega)
      rw [show d + 16 * (i + 1) = d + 16 + 16 * i by omega]
      exact ⟨v0.trans (congrArg (BitVec.zeroExtend 64) (hread i (by omega))),
        v8.trans (read_away ufr (by omega) (by omega))⟩

private theorem vfill_one {im : Image} {s : MachineState} {d e : Nat}
    (hc : CodeAt im 0x1f64#64 ((vmidCode.drop 7).take 3)) (hp : s.pc = 0x1f64#64)
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W e) (hd : d % 8 = 0) (hb : d + 16 ≤ e)
    (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if d + 16 = e then 0x1f70#64 else 0x1f64#64) ∧
      t.getReg .x9 = W (d + 16) ∧ RegsPreserved [.x9] s t ∧
      t.getMem (W d) = s.getReg .x5 ∧ (∀ q, q ≠ W d → t.getMem q = s.getMem q) ∧
      MemEqOutside [(d, d + 16)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := symRun_sound bVFill hc s hp (by
    simp only [Result.obligs, bVFill.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; exact hd))
  let t := bVFill.res.toState s
  have hdn : s.getReg .x9 + 16#64 = W (d + 16) := by rw [h9, W, W, BitVec.ofNat_add]
  have hmem : ∀ q, t.getMem q = if q = W d then s.getReg .x5 else s.getMem q := fun q => by
    simp only [t, Result.toState_getMem, bVFill.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero]
  refine ⟨t, st, ?_, hdn, SymState.regsPreserved rfl s _, by rw [hmem, if_pos rfl],
    fun q hq => by rw [hmem, if_neg hq], ?_⟩
  · change (if (s.getReg .x9 + 16#64 != s.getReg .x10) = true then 0x1f64#64 else 0x1f70#64) = _
    simp only [hdn, h10, bne_iff_ne, ne_eq, vstop_iff hb he]
    split_ifs <;> rfl
  · intro q hq
    have hout := hq _ (List.mem_singleton.mpr rfl)
    rw [hmem, if_neg]; intro e; rw [e, W, bv_ofNat_toNat_of_lt (by omega)] at hout; omega

private theorem vfill_run {im : Image} (hc : CodeAt im 0x1f64#64 ((vmidCode.drop 7).take 3)) :
    ∀ n {s : MachineState} {d : Nat}, s.pc = 0x1f64#64 →
      s.getReg .x9 = W d → s.getReg .x10 = W (d + 16 * (n + 1)) → d % 8 = 0 →
      d + 16 * (n + 1) ≤ MEMORY_BYTES →
      ∃ t, Steps im s (3 * (n + 1)) (3 * (n + 1)) t ∧ t.pc = 0x1f70#64 ∧
        t.getReg .x9 = W (d + 16 * (n + 1)) ∧ RegsPreserved [.x9] s t ∧
        (∀ i < n + 1, t.getMem (W (d + 16 * i)) = s.getReg .x5 ∧
          t.getMem (W (d + 16 * i + 8)) = s.getMem (W (d + 16 * i + 8))) ∧
        MemEqOutside [(d, d + 16 * (n + 1))] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro n
  induction n with
  | zero =>
    intro s d hp h9 h10 hd hb
    obtain ⟨t, st, tp, t9, tr, tm0, tmn, tfr⟩ := vfill_one hc hp h9 h10 hd (by omega) hb
    rw [if_pos (by omega)] at tp
    refine ⟨t, st, tp, t9, tr, fun i hi => ?_, by simpa using tfr⟩
    obtain rfl : i = 0 := by omega
    refine ⟨by simpa using tm0, tmn _ (fun e => by
      have := congrArg BitVec.toNat e
      rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)⟩
  | succ n ih =>
    intro s d hp h9 h10 hd hb
    obtain ⟨u, su, up, u9, ur, um0, umn, ufr⟩ := vfill_one hc hp h9 h10 hd (by omega) hb
    rw [if_neg (by omega)] at up
    have u10 : u.getReg .x10 = W ((d + 16) + 16 * (n + 1)) := by
      rw [ur .x10 (by decide), h10, show d + 16 * (n + 1 + 1) = (d + 16) + 16 * (n + 1) by omega]
    obtain ⟨t, ut, tp, t9, tr, tw, tfr⟩ := ih up u9 u10 (by omega) (by omega)
    have tfr' := merge ufr tfr (by omega) (by omega)
    rw [show d + 16 + 16 * (n + 1) = d + 16 * (n + 1 + 1) by omega] at tfr'
    refine ⟨t, by rw [show 3 * (n + 1 + 1) = 3 + 3 * (n + 1) by omega]; exact su.trans ut, tp,
      by rw [t9, show d + 16 + 16 * (n + 1) = d + 16 * (n + 1 + 1) by omega],
      fun r hr => (tr r hr).trans (ur r hr), ?_, tfr'⟩
    rintro (_ | i) hi
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact ⟨(read_away tfr (by omega) (by omega)).trans um0,
        (read_away tfr (by omega) (by omega)).trans (umn _ (fun e => by
          have := congrArg BitVec.toNat e
          rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega))⟩
    · obtain ⟨v0, v8⟩ := tw i (by omega)
      rw [ur .x5 (by decide)] at v0
      rw [show d + 16 * (i + 1) = d + 16 + 16 * i by omega]
      exact ⟨v0, v8.trans (read_away ufr (by omega) (by omega))⟩

private theorem vpatchA_run {im : Image} {s : MachineState}
    (hA : CodeAt im 0x13cc#64 patchA) (hp : s.pc = 0x13cc#64)
    (h11 : s.getReg .x11 = W 0xfffec0) (h9 : s.getReg .x9 = W 0xfffa70)
    (h12 : s.getReg .x12 = 3#64 <<< 56) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x2b74#64 ∧
      t.getReg .x11 = W 0xfffed0 ∧ t.getReg .x9 = W 0xfffa70 ∧
      t.getReg .x10 = W 0xfffdb0 ∧ t.getReg .x12 = 3#64 <<< 56 ∧
      t.getMem (W 0xfffa50) = (read s 0xfffec8).zeroExtend 64 ∧
      t.getMem (W 0xfffa58) = s.getMem (W 0xfffa58) ∧
      t.getMem (W 0xfffa60) = (read s 0xfffecc).zeroExtend 64 ∧
      t.getMem (W 0xfffa68) = s.getMem (W 0xfffa68) ∧
      MemEqOutside [(0xfffa50, 0xfffa70)] s t := by
  have f1 : fetch im s = some (.base (.LWU .x5 .x11 8#12)) :=
    (CodeAt.fetch_at hA 0 0x0085e283#32 rfl s (by simpa [BitVec.add_zero] using hp)).trans rfl
  have s1 := step_lwu f1 (a := 0xfffec8) (by rw [h11]; rfl) (by decide) (by decide)
  let u1 := (s.setReg .x5 ((read s 0xfffec8).zeroExtend 64)).setPC (s.pc + 4#64)
  have hu1p : u1.pc = 0x13d0#64 := by simp only [u1, hp]; rfl
  have f2 : fetch im u1 = some (.base (.LWU .x6 .x11 12#12)) :=
    (CodeAt.fetch_at hA 1 0x00c5e303#32 rfl u1 hu1p).trans rfl
  have s2 := step_lwu f2 (a := 0xfffecc) (by change s.getReg .x11 + 12#64 = _; rw [h11]; rfl) (by decide) (by decide)
  let u2 := (u1.setReg .x6 ((read u1 0xfffecc).zeroExtend 64)).setPC (u1.pc + 4#64)
  have hu2p : u2.pc = 0x13d4#64 := by simp only [u2, hu1p]; rfl
  have hu2_5 : u2.getReg .x5 = (read s 0xfffec8).zeroExtend 64 := by
    change (u1.setReg .x6 ((read u1 0xfffecc).zeroExtend 64)).getReg .x5 = _
    rw [MachineState.getReg_setReg_ne u1 .x6 .x5 _ (by decide)]
    change (s.setReg .x5 ((read s 0xfffec8).zeroExtend 64)).getReg .x5 = _
    exact MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ .x0)
  have hu2_6 : u2.getReg .x6 = (read s 0xfffecc).zeroExtend 64 := by
    simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]; rfl
  have hu2_9 : u2.getReg .x9 = W 0xfffa70 := h9
  have hu2_11 : u2.getReg .x11 = W 0xfffec0 := h11
  have hu2_12 : u2.getReg .x12 = 3#64 <<< 56 := h12
  have s3 := symRun_sound bVPatchA (CodeAt.sub hA 2 5 (by decide)) u2 hu2p (by
    simp only [Result.obligs, bVPatchA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_9]; decide)
  let t := bVPatchA.res.toState u2
  have mt (q : Word) : t.getMem q = memEval u2 bVPatchA.res.st.mem q := rfl
  refine ⟨t, (s1.trans s2).trans s3, rfl,
    by change u2.getReg .x11 + 16#64 = _; rw [hu2_11]; rfl, hu2_9,
    by change u2.getReg .x9 + 832#64 = _; rw [hu2_9]; rfl, hu2_12, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mt]; simp only [bVPatchA.res, memEval, Addr.eval, E.eval, hu2_9, hu2_5, hu2_6]; rw [if_neg (by decide), if_pos (by decide)]
  · rw [mt]; simp only [bVPatchA.res, memEval, Addr.eval, E.eval, hu2_9]; rw [if_neg (by decide), if_neg (by decide)]; rfl
  · rw [mt]; simp only [bVPatchA.res, memEval, Addr.eval, E.eval, hu2_9, hu2_5, hu2_6]; rw [if_pos (by decide)]
  · rw [mt]; simp only [bVPatchA.res, memEval, Addr.eval, E.eval, hu2_9]; rw [if_neg (by decide), if_neg (by decide)]; rfl
  · intro q hq
    have hout := hq _ (List.mem_singleton.mpr rfl)
    rw [mt]; simp only [bVPatchA.res, memEval, Addr.eval, E.eval, hu2_9]
    rw [if_neg (by intro e; rw [e] at hout; revert hout; decide),
        if_neg (by intro e; rw [e] at hout; revert hout; decide)]; rfl

def rodecVarint : Nat → Nat → Word → Option (Word × Word × Nat × Nat)
  | 0, _, _ => none
  | f + 1, p, acc =>
    if p < 301 then
      let sb := (rodecStream.getD p 0#8).signExtend 64
      let acc' := (acc <<< 7) + sb
      if BitVec.slt sb 0#64 then some (acc', sb, p + 1, 5)
      else match rodecVarint f (p + 1) acc' with
        | none => none
        | some (a, l, p', st) => some (a, l, p', 5 + st)
    else none

def rodecDecode : Nat → Nat → List Word → Option (List Word × Nat × Nat)
  | 0, p, out => some (out, p, 0)
  | n + 1, p, out =>
    match rodecVarint 12 p 0#64 with
    | none => none
    | some (x5, x6, p', vst) =>
      let x5' := x5 + 92#64
      if BitVec.ult x5' x6 then
        match rodecDecode n p' (out ++ [x5']) with
        | none => none
        | some (out', pf, st) => some (out', pf, 1 + vst + 2 + 3 + st)
      else
        let d := (0#64 - x5').toNat
        if 1 ≤ d ∧ d ≤ out.length then
          let w0 := out.getD (out.length - d) 0#64
          let w := if x5' + 1#64 != 0#64 then w0 else w0 + (3#64 <<< 56)
          let extra := if x5' + 1#64 != 0#64 then 0 else 3
          match rodecDecode n p' (out ++ [w]) with
          | none => none
          | some (out', pf, st) => some (out', pf, 1 + vst + 2 + 5 + extra + 3 + st)
        else none

def rodecTarget : List Byte := infoBlock ++ (List.replicate 136 0 ++ rounds)
theorem rodecTarget_len : rodecTarget.length = 832 := by
  simp only [rodecTarget, List.length_append, hmeta, List.length_replicate, hrnd]

def rodecTargetWords : List Word :=
  (List.range 104).map fun i => bytesToWordLE ((rodecTarget.drop (8 * i)).take 8)

theorem rodec_check : rodecDecode 104 0 [] = some (rodecTargetWords, 301, 2282) := by
  decide +kernel

private def OutAt (out : List Word) (s : MachineState) : Prop :=
  ∀ j < out.length, s.getMem (W (0xfffa70 + 8 * j)) = out.getD j 0#64

private theorem rodecVarint_run {im : Image} (hLa : CodeAt im 0x2b74#64 vlateCode) :
    ∀ f p acc a l p' vst (s : MachineState),
      rodecVarint f p acc = some (a, l, p', vst) →
      s.pc = 0x2b78#64 → s.getReg .x11 = W (0xfffed0 + p) → s.getReg .x5 = acc →
      DataAt rodecStream 0xfffed0 s →
      ∃ t, Steps im s vst vst t ∧ t.pc = 0x2b8c#64 ∧
        t.getReg .x5 = a ∧ t.getReg .x6 = l ∧ t.getReg .x11 = W (0xfffed0 + p') ∧
        RegsPreserved [.x5, .x6, .x11] s t ∧ (∀ q, t.getMem q = s.getMem q) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [rodecVarint] at h
  | succ f ih =>
    intro p acc a l p' vst s hspec hpc hx11 hx5 hro
    unfold rodecVarint at hspec
    split at hspec
    · rename_i hp
      dsimp only at hspec
      set sb := (rodecStream.getD p 0#8).signExtend 64
      set acc' := (acc <<< 7) + sb
      have hf1 : fetch im s = some (.base (.LB .x6 .x11 0#12)) :=
        (CodeAt.fetch_at hLa 1 0x00058303#32 rfl s hpc).trans rfl
      have hs1 := step_lb hf1 (a := 0xfffed0 + p) (by rw [hx11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
        (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; omega)
      let u1 := (s.setReg .x6 ((s.getByte (W (0xfffed0 + p))).signExtend 64)).setPC (s.pc + 4#64)
      have hu1p : u1.pc = 0x2b7c#64 := by simp only [u1, hpc]; rfl
      have hu1_6 : u1.getReg .x6 = sb := by
        simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0),
          rodec_getByte hro hp, sb]
      have hu1_5 : u1.getReg .x5 = acc := hx5
      have hu1_11 : u1.getReg .x11 = W (0xfffed0 + p) := hx11
      have hs2 := symRun_sound bRStep (CodeAt.sub hLa 2 4 (by decide)) u1 hu1p trivial
      let u2 := bRStep.res.toState u1
      have hu2_5 : u2.getReg .x5 = acc' := by
        simp only [u2, Result.toState, SymState.toState_getReg, bRStep.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_6, acc']; rfl
      have hu2_6 : u2.getReg .x6 = sb := hu1_6
      have hu2_11 : u2.getReg .x11 = W (0xfffed0 + (p + 1)) := by
        change u1.getReg .x11 + 1#64 = _
        rw [hu1_11, show (1#64 : Word) = W 1 from rfl, W, W, ← BitVec.ofNat_add]
        exact congrArg W (by omega)
      have hu2_rp : RegsPreserved [.x5, .x6, .x11] s u2 := by
        have r2 : RegsPreserved [.x5, .x11] u1 u2 := SymState.regsPreserved rfl u1 _
        intro r hr
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x11 := by simp at hr; exact hr
        exact (r2 r (by simp [hne.1, hne.2.2])).trans (MachineState.getReg_setReg_ne s .x6 r _ hne.2.1.symm)
      have hu2_mem : ∀ q, u2.getMem q = s.getMem q := fun _ => rfl
      split at hspec
      · rename_i hneg
        simp only [Option.some.injEq, Prod.mk.injEq] at hspec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
        have hu2p : u2.pc = 0x2b8c#64 := by
          simp only [u2, Result.toState, SymState.toState_pc, bRStep.res, E.eval, CmpOp.eval, hu1_6, hneg,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨u2, hs1.trans hs2, hu2p, hu2_5, hu2_6, hu2_11, hu2_rp, hu2_mem⟩
      · rename_i hpos
        cases hrec : rodecVarint f (p + 1) acc' with
        | none => rw [hrec] at hspec; cases hspec
        | some res =>
          rw [hrec] at hspec
          obtain ⟨a0, l0, p0, st0⟩ := res
          simp only [Option.some.injEq, Prod.mk.injEq] at hspec
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
          have hslt_f : BitVec.slt sb 0#64 = false := Bool.eq_false_iff.mpr hpos
          have hu2p : u2.pc = 0x2b78#64 := by
            simp only [u2, Result.toState, SymState.toState_pc, bRStep.res, E.eval, CmpOp.eval, hu1_6, hslt_f,
              Bool.not_false, ↓reduceIte]
          obtain ⟨t, ht, htp, ht5, ht6, ht11, htrp, htm⟩ :=
            ih (p + 1) acc' a0 l0 p0 st0 u2 hrec hu2p hu2_11 hu2_5 hro
          exact ⟨t, (hs1.trans hs2).trans ht, htp, ht5, ht6, ht11,
            fun r hr => (htrp r hr).trans (hu2_rp r hr), fun q => (htm q).trans (hu2_mem q)⟩
    · cases hspec

private theorem rodec_copy_addr {i d : Nat} {x5' : Word}
    (hd : d = (0#64 - x5').toNat) (hd1 : 1 ≤ d) (hdi : d ≤ i) (hi : i < 104) :
    W (0xfffa70 + 8 * i) + (x5' <<< 3) = W (0xfffa70 + 8 * (i - d)) := by
  have hx : x5' = 0#64 - W d := by
    have : W d = 0#64 - x5' := by
      apply BitVec.eq_of_toNat_eq
      rw [W, bv_ofNat_toNat_of_lt (by omega), hd]
    rw [this]; bv_omega
  rw [hx]
  have hsh : (0#64 - W d) <<< 3 = 0#64 - W (8 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, W, Nat.shiftLeft_eq]
    have h1 : d < 2 ^ 64 := by omega
    have h2 : 8 * d < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  rw [hsh]
  rw [show 0xfffa70 + 8 * i = (0xfffa70 + 8 * (i - d)) + 8 * d by omega, W, BitVec.ofNat_add]
  bv_omega

private theorem rodecLoop_run {im : Image} (hLa : CodeAt im 0x2b74#64 vlateCode)
    (hB : CodeAt im 0x1448#64 patchB) (hE : CodeAt im 0x215c#64 vendCode) :
    ∀ n p out outF pF tot (s : MachineState),
      out.length + n = 104 →
      rodecDecode n p out = some (outF, pF, tot) →
      s.pc = (if n = 0 then 0x2168#64 else 0x2b74#64) →
      s.getReg .x9 = W (0xfffa70 + 8 * out.length) →
      s.getReg .x10 = W 0xfffdb0 →
      s.getReg .x11 = W (0xfffed0 + p) →
      s.getReg .x12 = 3#64 <<< 56 →
      OutAt out s → DataAt rodecStream 0xfffed0 s →
      ∃ t, Steps im s tot tot t ∧ t.pc = 0x2168#64 ∧
        t.getReg .x9 = W 0xfffdb0 ∧ t.getReg .x10 = W 0xfffdb0 ∧
        OutAt outF t ∧ MemEqOutside [(0xfffa70 + 8 * out.length, 0xfffdb0)] s t := by
  intro n
  induction n with
  | zero =>
    intro p out outF pF tot s hlen hspec hpc h9 h10 _ _ hout _
    simp only [rodecDecode] at hspec
    cases hspec
    rw [if_pos rfl] at hpc
    have h9' : s.getReg .x9 = W 0xfffdb0 := by rw [h9, show 0xfffa70 + 8 * out.length = 0xfffdb0 by omega]
    exact ⟨s, Steps.refl _, hpc, h9', h10, hout, fun _ _ => rfl⟩
  | succ n ih =>
    intro p out outF pF tot s hlen hspec hpc h9 h10 h11 h12 hout hro
    rw [if_neg (Nat.succ_ne_zero n)] at hpc
    unfold rodecDecode at hspec
    cases hv : rodecVarint 12 p 0#64 with
    | none => rw [hv] at hspec; cases hspec
    | some vres =>
      rw [hv] at hspec
      obtain ⟨x5, x6, p', vst⟩ := vres
      dsimp only at hspec
      set x5' := x5 + 92#64
      have hs0 := symRun_sound bRInit (CodeAt.sub hLa 0 1 (by decide)) s hpc trivial
      let u0 := bRInit.res.toState s
      obtain ⟨u1, hsv, hu1p, hu1_5, hu1_6, hu1_11, hu1_rp, hu1_mem⟩ :=
        rodecVarint_run hLa 12 p 0#64 x5 x6 p' vst u0 hv rfl h11 rfl hro
      have hu1_9 : u1.getReg .x9 = W (0xfffa70 + 8 * out.length) := (hu1_rp .x9 (by decide)).trans h9
      have hu1_10 : u1.getReg .x10 = W 0xfffdb0 := (hu1_rp .x10 (by decide)).trans h10
      have hu1_12 : u1.getReg .x12 = 3#64 <<< 56 := (hu1_rp .x12 (by decide)).trans h12
      have hs2 := symRun_sound bRChk (CodeAt.sub hLa 6 2 (by decide)) u1 hu1p trivial
      let u2 := bRChk.res.toState u1
      have hu2_5 : u2.getReg .x5 = x5' := by
        simp only [u2, Result.toState, SymState.toState_getReg, bRChk.res, RegFile.get, E.eval, BinOp.eval, hu1_5, x5']
      have hu2_9 : u2.getReg .x9 = W (0xfffa70 + 8 * out.length) := hu1_9
      have hu2_10 : u2.getReg .x10 = W 0xfffdb0 := hu1_10
      have hu2_11 : u2.getReg .x11 = W (0xfffed0 + p') := hu1_11
      have hu2_12 : u2.getReg .x12 = 3#64 <<< 56 := hu1_12

      have finish (w : Word) (u : MachineState) (stPre : Nat)
          (hpre : Steps im s stPre stPre u) (hup : u.pc = 0x215c#64)
          (hu9 : u.getReg .x9 = W (0xfffa70 + 8 * out.length))
          (hu10 : u.getReg .x10 = W 0xfffdb0)
          (hu11 : u.getReg .x11 = W (0xfffed0 + p'))
          (hu12 : u.getReg .x12 = 3#64 <<< 56)
          (hu5 : u.getReg .x5 = w) (hum : ∀ q, u.getMem q = s.getMem q)
          (hrec : rodecDecode n p' (out ++ [w]) = some (outF, pF, tot - (stPre + 3)))
          (htot : stPre + 3 ≤ tot) :
          ∃ t, Steps im s tot tot t ∧ t.pc = 0x2168#64 ∧
            t.getReg .x9 = W 0xfffdb0 ∧ t.getReg .x10 = W 0xfffdb0 ∧
            OutAt outF t ∧ MemEqOutside [(0xfffa70 + 8 * out.length, 0xfffdb0)] s t := by
        have hstW := symRun_sound bRStore (CodeAt.sub hE 0 3 (by decide)) u hup (by
          simp only [Result.obligs, bRStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9, BitVec.add_zero]
          have hm : MEMORY_BYTES = 2 ^ 24 := rfl
          exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega))
        let u' := bRStore.res.toState u
        have hstW' : Steps im u 3 3 u' := hstW
        have hu'9 : u'.getReg .x9 = W (0xfffa70 + 8 * (out ++ [w]).length) := by
          change u.getReg .x9 + 8#64 = _
          rw [hu9, show (8#64 : Word) = W 8 from rfl, W, W, ← BitVec.ofNat_add, List.length_append]
          simp only [List.length_singleton]; exact congrArg W (by omega)
        have hu'p : u'.pc = if n = 0 then 0x2168#64 else 0x2b74#64 := by
          change (if (u.getReg .x9 + 8#64 != u.getReg .x10) = true then 0x2b74#64 else 0x2168#64) = _
          have ha : u.getReg .x9 + 8#64 = W (0xfffa70 + 8 * (out.length + 1)) := by
            rw [hu9, show (8#64 : Word) = W 8 from rfl, W, W, ← BitVec.ofNat_add]
            exact congrArg W (by omega)
          simp only [ha, hu10, bne_iff_ne, ne_eq, vstop_iff (d := 0xfffa70 + 8 * (out.length + 1)) (e := 0xfffdb0) (by omega) (by decide)]
          by_cases hn0 : n = 0
          · rw [if_pos hn0, if_neg (by omega)]
          · rw [if_neg hn0, if_pos (by omega)]
        have hu'mem : ∀ q, u'.getMem q = if q = W (0xfffa70 + 8 * out.length) then w else s.getMem q := fun q => by
          simp only [u', Result.toState_getMem, bRStore.res, memEval, Addr.eval, E.eval, hu9, hu5, BitVec.add_zero, hum]
        have hu'out : OutAt (out ++ [w]) u' := by
          intro j hj
          rw [List.length_append, List.length_singleton] at hj
          rw [hu'mem]
          by_cases hje : j = out.length
          · subst hje; rw [if_pos rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
          · rw [if_neg (fun e => hje (by
              have := congrArg BitVec.toNat e
              rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
            rw [List.getD_append _ _ _ _ (by omega)]; exact hout j (by omega)
        have hu'ro : DataAt rodecStream 0xfffed0 u' := by
          intro j hj
          rw [hrodec] at hj
          rw [hu'mem, if_neg (fun e => by
            have := congrArg BitVec.toNat e
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
          exact hro j (by rw [hrodec]; exact hj)
        have hu'fr : MemEqOutside [(0xfffa70 + 8 * out.length, 0xfffa70 + 8 * (out ++ [w]).length)] s u' := by
          intro q hq
          have hout' := hq _ (List.mem_singleton.mpr rfl)
          rw [hu'mem, if_neg (fun e => by
            have hqn := congrArg BitVec.toNat e
            rw [bv_ofNat_toNat_of_lt (by omega)] at hqn
            rw [List.length_append, List.length_singleton] at hout'
            omega)]
        obtain ⟨t, ht, htp, ht9, ht10, htout, htfr⟩ :=
          ih p' (out ++ [w]) outF pF (tot - (stPre + 3)) u' (by simp; omega) hrec hu'p hu'9 hu10 hu11 hu12 hu'out hu'ro
        exact ⟨t, ((hpre.trans hstW').trans ht).of_eq (by omega) (by omega), htp, ht9, ht10, htout,
          merge hu'fr htfr (by simp) (by simp; omega)⟩
      by_cases hlit : BitVec.ult x5' x6 = true
      · rw [if_pos hlit] at hspec
        cases hrec : rodecDecode n p' (out ++ [x5']) with
        | none => rw [hrec] at hspec; cases hspec
        | some r2 =>
          rw [hrec] at hspec
          obtain ⟨o2, p2, s2⟩ := r2
          cases hspec
          have hu2p : u2.pc = 0x215c#64 := by
            simp only [u2, Result.toState, SymState.toState_pc, bRChk.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6]
            change (if BitVec.ult x5' x6 = true then 0x215c#64 else 0x2b94#64) = _; rw [if_pos hlit]
          exact finish x5' u2 (1 + vst + 2) ((hs0.trans hsv).trans hs2) hu2p hu2_9 hu2_10 hu2_11 hu2_12 hu2_5
            (fun q => hu1_mem q) (by simpa [Nat.add_sub_cancel_left] using hrec) (by omega)
      · have hlitF : BitVec.ult x5' x6 = false := Bool.eq_false_iff.mpr hlit
        rw [if_neg hlit] at hspec
        set d := (0#64 - x5').toNat
        split at hspec
        · rename_i hdb
          set w0 := out.getD (out.length - d) 0#64
          set w := if x5' + 1#64 != 0#64 then w0 else w0 + (3#64 <<< 56)
          set extra := if x5' + 1#64 != 0#64 then 0 else 3
          cases hrec : rodecDecode n p' (out ++ [w]) with
          | none => rw [hrec] at hspec; cases hspec
          | some r2 =>
            rw [hrec] at hspec
            obtain ⟨o2, p2, s2⟩ := r2
            cases hspec
            have hu2p : u2.pc = 0x2b94#64 := by
              simp only [u2, Result.toState, SymState.toState_pc, bRChk.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6]
              change (if BitVec.ult x5' x6 = true then 0x215c#64 else 0x2b94#64) = _; rw [if_neg hlit]
            have haddr : u2.getReg .x9 + (u2.getReg .x5 <<< 3) = W (0xfffa70 + 8 * (out.length - d)) := by
              rw [hu2_9, hu2_5]; exact rodec_copy_addr rfl hdb.1 hdb.2 (by omega)
            have hs3 := symRun_sound bRCopy (CodeAt.sub hLa 8 5 (by decide)) u2 hu2p (by
              simp only [Result.obligs, bRCopy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
              have ha' : u2.getReg .x9 + (u2.getReg .x5 <<< ((3#64).toNat % 64)) = W (0xfffa70 + 8 * (out.length - d)) := haddr
              rw [ha']
              have hm : MEMORY_BYTES = 2 ^ 24 := rfl
              exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
                (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega))
            let u3 := bRCopy.res.toState u2
            have hu3_5 : u3.getReg .x5 = w0 := by
              simp only [u3, Result.toState, SymState.toState_getReg, bRCopy.res, RegFile.get, E.eval, BinOp.eval]
              change u2.getMem (u2.getReg .x9 + (u2.getReg .x5 <<< 3)) = w0
              rw [haddr]; change u1.getMem _ = w0; rw [hu1_mem]; exact hout (out.length - d) (by omega)
            by_cases hinc : (x5' + 1#64 != 0#64) = true
            · have hw : w = w0 := if_pos hinc
              have hex : extra = 0 := if_pos hinc
              have hu3p : u3.pc = 0x215c#64 := by
                simp only [u3, Result.toState, SymState.toState_pc, bRCopy.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hinc, ↓reduceIte]
              exact finish w u3 (1 + vst + 2 + 5) (((hs0.trans hsv).trans hs2).trans hs3) hu3p hu2_9 hu2_10 hu2_11 hu2_12
                (hu3_5.trans hw.symm) (fun q => hu1_mem q)
                (by rw [hex, Nat.add_zero]; simpa [Nat.add_sub_cancel_left] using hrec) (by omega)
            · have hw : w = w0 + (3#64 <<< 56) := if_neg hinc
              have hex : extra = 3 := if_neg hinc
              have hu3p : u3.pc = 0x2ba8#64 := by
                simp only [u3, Result.toState, SymState.toState_pc, bRCopy.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5,
                  Bool.eq_false_iff.mpr hinc, Bool.false_eq_true, ↓reduceIte]
              have hs4 := symRun_sound bRJmpB (CodeAt.sub hLa 13 1 (by decide)) u3 hu3p trivial
              let u4 := bRJmpB.res.toState u3
              have hs5 := symRun_sound bRPatchB hB u4 rfl trivial
              let u5 := bRPatchB.res.toState u4
              have hu5_5 : u5.getReg .x5 = w := by
                change u3.getReg .x5 + u3.getReg .x12 = w
                rw [hu3_5]; change w0 + u2.getReg .x12 = w; rw [hu2_12, hw]
              exact finish w u5 (1 + vst + 2 + 5 + 3) (((((hs0.trans hsv).trans hs2).trans hs3).trans hs4).trans hs5)
                rfl hu2_9 hu2_10 hu2_11 hu2_12 hu5_5 (fun q => hu1_mem q)
                (by rw [hex]; simpa [Nat.add_sub_cancel_left] using hrec) (by omega)
        · cases hspec

shrincs_block bVClear := symRun {} (vendCode.drop 4) 0x216c#64 4

private theorem vclear_run {im : Image} (hc : CodeAt im 0x216c#64 (vendCode.drop 4)) :
    ∀ n {s : MachineState} {d : Nat}, s.pc = 0x216c#64 →
      s.getReg .x9 = W d → s.getReg .x10 = W (d + 8 * (n + 1)) → d % 8 = 0 →
      d + 8 * (n + 1) ≤ MEMORY_BYTES →
      ∃ t, Steps im s (3 * (n + 1)) (3 * (n + 1)) t ∧ t.pc = 0x2178#64 ∧
        (∀ i < n + 1, t.getMem (W (d + 8 * i)) = 0#64) ∧
        MemEqOutside [(d, d + 8 * (n + 1))] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro n
  induction n with
  | zero =>
    intro s d hp h9 h10 hd hb
    have st := symRun_sound bVClear hc s hp (by
      simp only [Result.obligs, bVClear.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; exact hd))
    let t := bVClear.res.toState s
    have hdn : s.getReg .x9 + 8#64 = W (d + 8) := by rw [h9, show (8#64 : Word) = W 8 from rfl, W, W, ← BitVec.ofNat_add]
    have htp : t.pc = 0x2178#64 := by
      change (if (s.getReg .x9 + 8#64 != s.getReg .x10) = true then 0x216c#64 else 0x2178#64) = _
      simp only [hdn, h10, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hmem : ∀ q, t.getMem q = if q = W d then 0#64 else s.getMem q := fun q => by
      simp only [t, Result.toState_getMem, bVClear.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero]
    refine ⟨t, st, htp,
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [Nat.mul_zero, Nat.add_zero, hmem, if_pos rfl]),
      (fun q hq => by
        have hout := hq _ (List.mem_singleton.mpr rfl)
        rw [hmem, if_neg]; intro e; have hqn := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega)] at hqn; omega)⟩
  | succ n ih =>
    intro s d hp h9 h10 hd hb
    have st := symRun_sound bVClear hc s hp (by
      simp only [Result.obligs, bVClear.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; exact hd))
    let u := bVClear.res.toState s
    have hdn : s.getReg .x9 + 8#64 = W (d + 8) := by rw [h9, show (8#64 : Word) = W 8 from rfl, W, W, ← BitVec.ofNat_add]
    have hup : u.pc = 0x216c#64 := by
      change (if (s.getReg .x9 + 8#64 != s.getReg .x10) = true then 0x216c#64 else 0x2178#64) = _
      simp only [hdn, h10, bne_iff_ne, ne_eq, vstop_iff (d := d + 8) (e := d + 8 * (n + 1 + 1)) (by omega) hb,
        show ¬(d + 8 = d + 8 * (n + 1 + 1)) by omega, not_false_eq_true, ↓reduceIte]
    have hmem : ∀ q, u.getMem q = if q = W d then 0#64 else s.getMem q := fun q => by
      simp only [u, Result.toState_getMem, bVClear.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero]
    have ufr : MemEqOutside [(d, d + 8)] s u := fun q hq => by
      have hout := hq _ (List.mem_singleton.mpr rfl)
      rw [hmem, if_neg]; intro e; have hqn := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at hqn; omega
    have u10 : u.getReg .x10 = W ((d + 8) + 8 * (n + 1)) := by
      change s.getReg .x10 = _; rw [h10, show d + 8 * (n + 1 + 1) = (d + 8) + 8 * (n + 1) by omega]
    obtain ⟨t, ut, tp, tw, tfr⟩ := ih hup hdn u10 (by omega) (by omega)
    have tfr' := merge ufr tfr (by omega) (by omega)
    rw [show d + 8 + 8 * (n + 1) = d + 8 * (n + 1 + 1) by omega] at tfr'
    refine ⟨t, by rw [show 3 * (n + 1 + 1) = 3 + 3 * (n + 1) by omega]; exact st.trans ut, tp, ?_, tfr'⟩
    rintro (_ | i) hi
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact (read_away tfr (by omega) (by omega)).trans (by rw [hmem, if_pos rfl])
    · rw [show d + 8 * (i + 1) = d + 8 + 8 * i by omega]; exact tw i (by omega)

theorem vinstall {im : Image} {s : MachineState}
    (hM : CodeAt im 0x1f48#64 vmidCode) (hE : CodeAt im 0x215c#64 vendCode)
    (hLa : CodeAt im 0x2b74#64 vlateCode) (hH : CodeAt im 0x1090#64 headH)
    (hA : CodeAt im 0x13cc#64 patchA) (hB : CodeAt im 0x1448#64 patchB)
    (hp : s.pc = 0x1090#64) (hx11 : s.getReg .x11 = W 0xfffe98) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (ld : DataAt vpacked 0xfffe98 s) (hzh : ZeroHi s) :
    ∃ t, Steps im s 2670 2670 t ∧ t.pc = 0x2178#64 ∧ DataAt layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0, 0x1000000)] s t := by
  unfold vpacked at ld
  obtain ⟨hl, x⟩ := DpBoot.split_data (b := 0xfffea0) ld (by rw [hlimit]) (by rw [hlimit])
  obtain ⟨hd, hro⟩ := DpBoot.split_data (b := 0xfffed0) x (by rw [hvdivs]) (by rw [hvdivs])

  obtain ⟨s1, t1, p1, r1_11, r1_9, r1_10, r1_12, d1, f1, zh1⟩ := vhead_run hH hp hx11 hx9 hl hzh
  have hd1 := keep hd f1 (by rw [hvdivs]; decide) (by right; decide)
  have c1 := (serial_iff vdivCells (a := 0xfffea0) (by decide) (by rw [hvdiv]; decide) (by rw [hvdiv])).mp hd1

  have t2a := symRun_sound bVShl (CodeAt.sub hM 0 1 (by decide)) s1 p1 trivial
  let s2a := bVShl.res.toState s1
  have r2a_12 : s2a.getReg .x12 = 3#64 <<< 56 := by
    change s1.getReg .x12 <<< 56 = _; rw [r1_12]
  obtain ⟨s2b, t2b, p2b, r2b_11, r2b_9, _, r2b_12, r2b_5, w2b, f2b⟩ :=
    vspread_run (CodeAt.sub hM 1 5 (by decide)) 9 (s := s2a) (a := 0xfffe98) (d := 0xfff7c0)
      rfl r1_11 r1_9 r1_10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2c := symRun_sound bVFillArg (CodeAt.sub hM 6 1 (by decide)) s2b p2b trivial
  let s2c := bVFillArg.res.toState s2b
  have r2c_10 : s2c.getReg .x10 = W (0xfff860 + 16 * (32 + 1)) := by
    change s2b.getReg .x9 + 528#64 = _; rw [r2b_9]; rfl
  obtain ⟨s2d, t2d, p2d, r2d_9, r2d_rp, w2d, f2d⟩ :=
    vfill_run (CodeAt.sub hM 7 3 (by decide)) 32 (s := s2c) (d := 0xfff860) rfl r2b_9 r2c_10 (by decide) (by decide)
  have t2e := symRun_sound bVMidJ (CodeAt.sub hM 10 1 (by decide)) s2d p2d trivial
  let s2 := bVMidJ.res.toState s2d

  have r2_11 : s2.getReg .x11 = W 0xfffec0 := (r2d_rp .x11 (by decide)).trans r2b_11
  have r2_9 : s2.getReg .x9 = W 0xfffa70 := r2d_9
  have r2_12 : s2.getReg .x12 = 3#64 <<< 56 := (r2d_rp .x12 (by decide)).trans (r2b_12.trans r2a_12)
  obtain ⟨s3, t3, p3, r3_11, r3_9, r3_10, r3_12, v50, v58, v60, v68, f3⟩ :=
    vpatchA_run hA rfl r2_11 r2_9 r2_12
  have f2 : MemEqOutside [(0xfff7c0, 0xfffa70)] s1 s2 := fun q hq => by
    have hout := hq _ (List.mem_singleton.mpr rfl)
    change s2d.getMem q = s1.getMem q
    rw [f2d q (by simp only [List.forall_mem_singleton]; omega)]
    change s2b.getMem q = s1.getMem q
    rw [f2b q (by simp only [List.forall_mem_singleton]; omega)]
    rfl
  have g2 : MemEqOutside [(0xfff7c0, 0xfffa70)] s1 s3 := fun q hq => by
    have hout := hq _ (List.mem_singleton.mpr rfl)
    exact (f3 q (by simp only [List.forall_mem_singleton]; omega)).trans (f2 q hq)
  have h2 := merge f1 g2 (by decide) (by decide)
  have d2 : DataAt (part 17) 0xfff7c0 s3 := by
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have r41 : read s2 0xfffec8 = vdivCells.getD 10 0 := by
      have e : read s2 0xfffec8 = read s1 0xfffec8 :=
        congrArg (fun w => extractWord32 w (byteOffset (W 0xfffec8) / 4))
          (f2 (alignToDword (W 0xfffec8)) (by simp only [List.forall_mem_singleton, alignToDword_toNat]; decide))
      rw [e, show (0xfffec8 : Nat) = 0xfffea0 + 4 * 10 by decide, c1 10 (by rw [hvdiv]; decide)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvdiv]; decide), Option.getD_some]
    have r42 : read s2 0xfffecc = vdivCells.getD 11 0 := by
      have e : read s2 0xfffecc = read s1 0xfffecc :=
        congrArg (fun w => extractWord32 w (byteOffset (W 0xfffecc) / 4))
          (f2 (alignToDword (W 0xfffecc)) (by simp only [List.forall_mem_singleton, alignToDword_toNat]; decide))
      rw [e, show (0xfffecc : Nat) = 0xfffea0 + 4 * 11 by decide, c1 11 (by rw [hvdiv]; decide)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvdiv]; decide), Option.getD_some]
    have fillv : s2c.getReg .x5 = (vdivCells.getD 9 0).zeroExtend 64 := by
      change s2b.getReg .x5 = _; rw [r2b_5]
      change (read s1 (0xfffe98 + 8 + 4 * 9)).zeroExtend 64 = _
      rw [show 0xfffe98 + 8 + 4 * 9 = 0xfffea0 + 4 * 9 by decide, c1 9 (by rw [hvdiv]; decide)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvdiv]; decide), Option.getD_some]
    intro i hi
    rw [hwide] at hi
    rw [div_value i (by omega), vcell (i / 2) (by omega)]
    by_cases lo : i / 2 < 10
    · rw [read_away f3 (by omega) (by omega), show s2.getMem _ = s2d.getMem _ from rfl,
        read_away f2d (by omega) (by omega), show s2c.getMem _ = s2b.getMem _ from rfl]
      obtain ⟨v0, v8⟩ := w2b (i / 2) (by omega)
      rw [vix, if_pos lo]
      rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [if_pos e, show 0xfff7c0 + 8 * i = 0xfff7c0 + 16 * (i / 2) by omega, v0]
        change (read s1 (0xfffe98 + 8 + 4 * (i / 2))).zeroExtend 64 = _
        rw [show 0xfffe98 + 8 + 4 * (i / 2) = 0xfffea0 + 4 * (i / 2) by omega, c1 (i / 2) (by rw [hvdiv]; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvdiv]; omega), Option.getD_some]
      · rw [if_neg (by omega), show 0xfff7c0 + 8 * i = 0xfff7c0 + 16 * (i / 2) + 8 by omega, v8]
        change s1.getMem (W (0xfff7c0 + 16 * (i / 2) + 8)) = 0#64
        rw [show 0xfff7c0 + 16 * (i / 2) + 8 = 0xfff7c8 + 16 * (i / 2) by omega]
        exact zh1 (i / 2) (by omega)
    · by_cases mid : i / 2 < 41
      · rw [read_away f3 (by omega) (by omega), show s2.getMem _ = s2d.getMem _ from rfl]
        obtain ⟨v0, v8⟩ := w2d (i / 2 - 10) (by omega)
        rw [vix, if_neg lo, if_pos mid]; rw [fillv] at v0
        rcases Nat.mod_two_eq_zero_or_one i with e | e
        · rw [if_pos e, show 0xfff7c0 + 8 * i = 0xfff860 + 16 * (i / 2 - 10) by omega]; exact v0
        · rw [if_neg (by omega), show 0xfff7c0 + 8 * i = 0xfff860 + 16 * (i / 2 - 10) + 8 by omega, v8]
          change s2b.getMem _ = _; rw [read_away f2b (by omega) (by omega)]
          change s1.getMem _ = 0#64
          rw [show 0xfff860 + 16 * (i / 2 - 10) + 8 = 0xfff7c8 + 16 * (i / 2) by omega]
          exact zh1 (i / 2) (by omega)
      · have hi4 : i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact v50.trans (by rw [r41]; rfl)
        · exact v58.trans (by
            change s2d.getMem (W 0xfffa58) = 0#64
            have h := (w2d 31 (by decide)).2
            rw [show 0xfff860 + 16 * 31 + 8 = 0xfffa58 by decide] at h
            rw [h]; change s2b.getMem (W 0xfffa58) = 0#64
            rw [read_away f2b (by decide) (by decide)]
            exact zh1 41 (by decide))
        · exact v60.trans (by rw [r42]; rfl)
        · exact v68.trans (by
            change s2d.getMem (W 0xfffa68) = 0#64
            have h := (w2d 32 (by decide)).2
            rw [show 0xfff860 + 16 * 32 + 8 = 0xfffa68 by decide] at h
            rw [h]; change s2b.getMem (W 0xfffa68) = 0#64
            rw [read_away f2b (by decide) (by decide)]
            exact zh1 42 (by decide))

  have hro3 := keep hro h2 (by rw [hrodec]; decide) (by right; decide)
  obtain ⟨s4, t4, p4, r4_9, r4_10, hout4, f4⟩ :=
    rodecLoop_run hLa hB hE 104 0 [] rodecTargetWords 301 2282 s3 rfl rodec_check p3 r3_9 r3_10 r3_11 r3_12
      (fun _ h => by simp at h) hro3
  have d3 : DataAt rodecTarget 0xfffa70 s4 := by
    intro i hi
    rw [rodecTarget_len] at hi
    have h := hout4 i (by simp [rodecTargetWords]; omega)
    rw [List.getD_eq_getElem?_getD, rodecTargetWords, List.getElem?_map,
      List.getElem?_range (by omega)] at h
    exact h
  have h3 := merge h2 f4 (by decide) (by decide)

  have t5a := symRun_sound bVClearArg (CodeAt.sub hE 3 1 (by decide)) s4 p4 trivial
  let s5a := bVClearArg.res.toState s4
  have r5a_10 : s5a.getReg .x10 = W (0xfffdb0 + 8 * (73 + 1)) := by change s4.getReg .x9 + 592#64 = _; rw [r4_9]; rfl
  obtain ⟨s5, t5b, p5, w5, f5⟩ := vclear_run (CodeAt.sub hE 4 3 (by decide)) 73
    (s := s5a) (d := 0xfffdb0) rfl r4_9 r5a_10 (by decide) (by decide)
  have d4 : DataAt (List.replicate 592 0) 0xfffdb0 s5 := by
    intro i hi
    rw [List.length_replicate] at hi
    rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
    exact (w5 i (by omega)).trans (by decide)
  have f5' : MemEqOutside [(0xfffdb0, 0x1000000)] s4 s5 := fun q hq =>
    (f5 q hq).trans (show s5a.getMem q = s4.getMem q from rfl)
  have tAll : Steps im s 2670 2670 s5 :=
    ((((((((t1.trans t2a).trans t2b).trans t2c).trans t2d).trans t2e).trans t3).trans t4).trans t5a).trans t5b
  refine ⟨s5, tAll, p5, ?_, merge h3 f5' (by decide) (by decide)⟩
  have z3 := keep d3 f5' (by rw [rodecTarget_len]; decide) (by left; rw [rodecTarget_len])
  have y3 := joinData z3 d4 (by rw [rodecTarget_len]) (by rw [rodecTarget_len])
  have k2 := merge f4 f5' (by decide) (by decide)
  have z2 := keep d2 k2 (by rw [hwide]; decide) (by left; rw [hwide]; decide)
  have y2 := joinData z2 y3 (by rw [hwide]) (by rw [hwide])
  have k1 := merge g2 k2 (by decide) (by decide)
  have z1 := keep d1 k1 (by rw [htop]; decide) (by left; rw [htop])
  have y1 := joinData z1 y2 (by rw [htop]) (by rw [htop])
  simpa only [layout, rodecTarget, List.append_assoc] using y1

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- Yukon P6b / V-RODEC: the verifier's stored rank part (at 0xfffd28): masks, generator packet,
limit, 12 divisor cells, and 301-byte Rodec stream (725 bytes total). -/
def vsgCompact := masks ++ (CwGen.packet ++ Tail.vpacked)

def vsgEntry : List (BitVec 32) := [0x01000437#32, 0xd2840413#32]

def vsgCode := vsgEntry ++ CwGen.coreCodeSplit

theorem vsgCompact_len : vsgCompact.length = 725 := by
  rw [vsgCompact, List.length_append, List.length_append, masks_len, CwGen.packet_len, Tail.vlen]

theorem vsgCode_len : vsgCode.length = 81 := by
  rw [vsgCode, List.length_append, CwGen.coreCodeSplit_len]; rfl

shrincs_block vsgEntryBlock := symRun {} vsgEntry 0x1000#64 3

theorem vsg_install (hc : CodeAt im pc vsgCode) (hM : CodeAt im 0x1f48 Tail.vmidCode)
    (hE : CodeAt im 0x215c Tail.vendCode) (hEa : CodeAt im 0x2900 Tail.vearlyCode)
    (hLa : CodeAt im 0x2b74 Tail.vlateCode) (hH : CodeAt im 0x1090 Tail.headH)
    (hA : CodeAt im 0x13cc Tail.patchA) (hB : CodeAt im 0x1448 Tail.patchB)
    (hpc : pc = 0x2cec) (hp : s.pc = pc) (d : DataAt vsgCompact 0xfffd28 s)
    (hzh : Tail.ZeroHi s) :
    ∃ t, Steps im s 26063 26063 t ∧ t.pc = 0x2178 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70, 0x1000000)] s t := by
  subst hpc
  have he : CodeAt im 0x2cec vsgEntry := by
    have h := CodeAt.sub hc 0 2 (by rw [vsgCode_len]; decide)
    rw [show (0x2cec : Word) + BitVec.ofNat 64 (4 * 0) = 0x2cec from BitVec.add_zero _] at h
    exact h
  have hcore : CodeAt im 0x2cf4#64 CwGen.coreCodeSplit := CodeAt.sub hc 2 79 (by rw [vsgCode_len])
  rw [vsgCompact] at d
  obtain ⟨m, z⟩ := DpBoot.split_data (b := 0xfffd38) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x, y⟩ := DpBoot.split_data (b := 0xfffe98) z (by rw [CwGen.packet_len]) (by rw [CwGen.packet_len])
  have e1 := symRun_reloc vsgEntryBlock rfl he s hp trivial
  let p := vsgEntryBlock.res.pc.eval s + (0x2cec#64 - 0x1000#64)
  let u := vsgEntryBlock.res.st.toState s p
  have up : u.pc = 0x2cf4#64 := bv_reloc_pc0 _ 8
  have u8 : u.getReg .x8 = W (0xfffd38 - 16) := rfl
  have um : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have m' : DataAt (part 6) (0xfffd38 - 16) u := fun i hi => (um _).trans (m i hi)
  have x' : DataAt CwGen.packet 0xfffd38 u := fun i hi => (um _).trans (x i hi)
  have y' : DataAt Tail.vpacked 0xfffe98 u := fun i hi => (um _).trans (y i hi)
  obtain ⟨t, st, tp, tm, td, ft, tx11, tx9⟩ :=
    CwGen.cw_install_core_split hcore hEa up (by decide) (by decide) (by decide) u8 m' x'
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y' ft (by rw [Tail.vlen]; decide) (by right; decide)
  have tzh : Tail.ZeroHi t := fun i hi =>
    (ft (W (0xfff7b8 + 16 * i)) (by
      simp only [List.forall_mem_singleton]
      rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      ((um _).trans (hzh i hi))
  obtain ⟨v, tv, vp, vr, vf⟩ := Tail.vinstall hM hE hLa hH hA hB tp tx11 tx9 ty tzh
  have vm := Tail.keep tm vf (by rw [masks_len]; decide) (by left; rw [masks_len]; decide)
  have vd := Tail.keep td vf (by rw [ranks_len]; decide) (by left; rw [ranks_len])
  rw [orig, show rest = Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v, (e1.trans st).trans tv, vp, joinData vm vxy (by rw [masks_len]) (by rw [masks_len]), ?_⟩
  exact fun q hq => (Tail.merge ft vf (by decide) (by decide) q hq).trans (um q)

end ShrincsGolfCandidate.S2769.Machine.RankBoot
