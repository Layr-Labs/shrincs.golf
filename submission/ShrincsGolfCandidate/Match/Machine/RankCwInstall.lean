-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: link divided rank loop to 357-byte verifier packet, 26,162 steps; idea: yukonautominer, submission ec8429a8)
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

theorem sg_install_split (hE : CodeAt im 0x4f18 (CwGen.sl 0 13)) (hjA : CodeAt im 0x4f4c [0x844fd06f#32])
    (hL : CodeAt im 0x1f90 (CwGen.sl 13 71)) (hjB : CodeAt im 0x20ac [0x6d10206f#32])
    (hF : CodeAt im 0x4f7c (CwGen.sl 84 1)) (ht : CodeAt im 0x4f80 Tail.code) (hp : s.pc = 0x4f18)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24369 24369 t ∧ t.pc = 0x5000 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have djA : decodeInstruction 0x844fd06f#32 = some (.base (.JAL .x0 2084932#21)) := rfl
  have djB : decodeInstruction 0x6d10206f#32 = some (.base (.JAL .x0 11984#21)) := rfl
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install_split (pcB := 0x1f5c) (pcF := 0x4f7c) hE
    (fun u hu => jump0 ((CodeAt.fetch_at hjA 0 0x844fd06f#32 rfl u hu).trans djA) (by rw [hu]; rfl))
    hL
    (fun u hu => jump0 ((CodeAt.fetch_at hjB 0 0x6d10206f#32 rfl u hu).trans djB) (by rw [hu]; rfl))
    hF hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tp' : t.pc = 0x4f80 := by rw [tp]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install ht tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,by rw [vp]; rfl,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {im : Image} {s t : MachineState} {i : Nat}

def headH : List (BitVec 32) := [0x01b00293#32, 0x02529293#32, 0x0054b023#32, 0x01048493#32, 0x2b048513#32, 0x3280006f#32]
def patchA : List (BitVec 32) := [0xe7058413#32, 0x0a048593#32, 0x29048613#32, 0x2f50006f#32]
def patchB : List (BitVec 32) := [0x01de0e33#32, 0x4a10006f#32]
def vmidCode : List (BitVec 32) := [0x00046283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x00b4e463#32, 0xfec4e6e3#32, 0x00440413#32, 0xfea492e3#32, 0x00300e93#32, 0x038e9e93#32, 0xfa300f13#32, 0x3a90006f#32]
def vendCode : List (BitVec 32) := [0x01c4b023#32, 0x00848493#32, 0x1bf4eee3#32]
def vlateCode : List (BitVec 32) := [0x34048f93#32, 0x00000293#32, 0x18240383#32, 0x00140413#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x05c28e13#32, 0xe27e6063#32, 0x003e1e13#32, 0x009e0e33#32, 0x000e3e03#32, 0xe1e39863#32, 0x969fe06f#32]

shrincs_block limitV := symRun {} ((headH.drop 0).take 6) 0x1084#64 6
shrincs_block argsV := symRun {} ((patchA.drop 0).take 4) 0x13c0#64 4
shrincs_block divV := symRun {} ((vmidCode.drop 1).take 4) 0x1ec4#64 4
shrincs_block testV := symRun {} ((vmidCode.drop 5).take 1) 0x1ed4#64 1
shrincs_block advV := symRun {} ((vmidCode.drop 6).take 2) 0x1ed8#64 2
shrincs_block setupV := symRun {} ((vmidCode.drop 8).take 4) 0x1ee0#64 4
shrincs_block endV := symRun {} ((vlateCode.drop 0).take 1) 0x2a94#64 1
shrincs_block resetV := symRun {} ((vlateCode.drop 1).take 1) 0x2a98#64 1
shrincs_block digitV := symRun {} ((vlateCode.drop 3).take 4) 0x2aa0#64 4
shrincs_block dispatchV := symRun {} ((vlateCode.drop 7).take 2) 0x2ab0#64 2
shrincs_block copyV := symRun {} ((vlateCode.drop 9).take 4) 0x2ab8#64 4
shrincs_block hopV := symRun {} ((vlateCode.drop 13).take 1) 0x2ac8#64 1
shrincs_block incV := symRun {} ((patchB.drop 0).take 2) 0x1430#64 2
shrincs_block storeV := symRun {} ((vendCode.drop 0).take 3) 0x20d4#64 3
shrincs_block padV := symRun {} (wipeCode.take 2) 0x2d44#64 2
shrincs_block clearV := symRun {} ((wipeCode.drop 2).take 3) 0x2d4c#64 3

def vdivCells : List (BitVec 32) := divCells.take 10 ++ (divCells.drop 41).take 2
def stream := VTape.descDisk.drop 2 ++ (rodec ++ tableDisk)
def vpacked := serial vdivCells ++ diskStream
theorem hvdiv : vdivCells.length = 12 := by decide +kernel
theorem hvdivs : (serial vdivCells).length = 48 := by rw [size,hvdiv]
theorem hstream : rodec.length = 301 := by decide +kernel
theorem slen : stream.length = 399 := by decide +kernel
theorem vlen : vpacked.length = 799 := by rw [vpacked,List.length_append,hvdivs,stream_len]

def rows := infoBlock ++ (List.replicate 136 0 ++ rounds)
theorem rows_len : rows.length = 832 := by
  rw [rows,List.length_append,List.length_append,hmeta,hrnd,List.length_replicate]

def row (i : Nat) : Word := bytesToWordLE ((rows.drop (8*i)).take 8)
def start (i : Nat) : Nat := ([0, 1, 3, 4, 5, 6, 8, 11, 12, 17, 26, 33, 43, 47, 48, 50, 59, 60, 62, 63, 64, 65, 67, 70, 71, 76, 86, 93, 103, 110, 112, 114, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 143, 144, 145, 146, 147, 150, 151, 156, 166, 173, 183, 187, 189, 191, 192, 198, 206, 209, 216, 219, 224, 227, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 263, 272, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 301] : List Nat).getD i 0
def digits (i : Nat) := start (i+1) - start i - 1
def digit (p : Nat) : Word := (rodec[p]?.getD 0).signExtend 64
def more (p : Nat) := !BitVec.slt (digit p) 0#64
def acc (p : Nat) : Nat → Word
  | 0 => 0
  | n+1 => (acc p n <<< 7) + digit (p+n)
def lastDigit (i : Nat) := digit (start i + digits i)
def encoded (i : Nat) := acc (start i) (digits i + 1) + 92#64
def plain (i : Nat) := BitVec.ult (encoded i) (lastDigit i)
def bump (i : Nat) := lastDigit i == 0xffffffffffffffa3#64
def refIndex (i : Nat) := i - (-(encoded i)).toNat
def dispatchCost (i : Nat) := if plain i then 2 else if bump i then 9 else 6
def rowCost (i : Nat) := 1 + 5 * (digits i + 1) + dispatchCost i + 3
def bill : Nat → Nat
  | 0 => 0
  | i+1 => bill i + rowCost i

-- Check the variable-length boundaries and both targets of the unsigned comparison.
theorem boundaries : ∀ i < 104,
    start i + digits i + 1 = start (i+1) ∧ start (i+1) ≤ 301 ∧
    (∀ j < digits i, more (start i+j) = true) ∧ more (start i + digits i) = false := by
  decide +kernel

theorem values : ∀ i < 104,
    if plain i then encoded i = row i else
      refIndex i < i ∧ (encoded i <<< 3) + W (0xfffa70 + 8*i) = W (0xfffa70 + 8*refIndex i) ∧
      (if bump i then row (refIndex i) + 0x0300000000000000#64 else row (refIndex i)) = row i := by
  decide +kernel

theorem bill_eq : bill 104 = 2258 := by decide +kernel

structure Fixed (s : MachineState) (i : Nat) : Prop where
  dst : s.getReg .x9 = W (0xfffa70 + 8*i)
  inc : s.getReg .x29 = 0x0300000000000000#64
  tag : s.getReg .x30 = 0xffffffffffffffa3#64
  stop : s.getReg .x31 = W 0xfffdb0

structure Input (s : MachineState) (i j : Nat) : Prop extends Fixed s i where
  src : s.getReg .x8 = W (0xfffd10 + (start i + j))
  val : s.getReg .x5 = acc (start i) j

theorem oneDigit (hc : CodeAt im 0x2a94 vlateCode) (hp : s.pc = 0x2a9c)
    (ld : DataAt stream 0xfffe70 s) {j : Nat} (r : Input s i j) (hb : start i + j < 301) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if more (start i+j) then 0x2a9c else 0x2ab0) ∧
      Input t i (j+1) ∧ t.getReg .x7 = digit (start i+j) ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LB .x7 .x8 386#12)) :=
    (CodeAt.fetch_at hc 2 0x18240383#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + signExtend12 386#12 = W (0xfffe70 + (34+(start i+j))) := by
    rw [r.src,show signExtend12 386#12 = W 386 from rfl,W,W,W,bv_ofNat_add]
    congr 1
    omega
  have valid : accessValid (s.getReg .x8 + signExtend12 386#12) 1 = true := by
    rw [a]
    apply accessValid_of_nat _ 1 _ (Nat.mod_one _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    unfold MEMORY_BYTES
    omega
  let u := (s.setReg .x7 (digit (start i+j))).setPC 0x2aa0
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (m := .load .b .x7 .x8 (signExtend12 386#12)) rfl s]
    rw [a] at valid
    simp only [Micro.exec, LoadKind.width, valid, if_true, LoadKind.read,a,hp,
      Lz.getByte_of_dataAt (by decide : 0xfffe70 % 8 = 0) ld (34+(start i+j)) (by rw [slen];omega) (by omega)]
    have dl : (VTape.descDisk.drop 2).length = 34 := rfl
    rw [stream,List.getElem?_append_right (by rw [dl];omega),dl,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hstream];omega)]
    rfl
  have go := symRun_sound digitV (CodeAt.sub hc 3 4 (by decide)) u rfl trivial
  let t := digitV.res.toState u
  have h7 : u.getReg .x7 = digit (start i+j) := rfl
  refine ⟨t,su.trans go,?_,⟨⟨r.dst,r.inc,r.tag,r.stop⟩,?_,?_⟩,h7,fun _ => rfl⟩
  · change (if !BitVec.slt (u.getReg .x7) 0#64 then _ else _) = _
    rw [h7]
    rfl
  · change s.getReg .x8 + 1#64 = _
    rw [r.src,← Nat.add_assoc,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  · change (s.getReg .x5 <<< 7) + digit (start i+j) = _
    rw [r.val,acc]

theorem readRow (hc : CodeAt im 0x2a94 vlateCode) (hp : s.pc = 0x2a9c)
    (ld : DataAt stream 0xfffe70 s) (hi : i < 104) (r : Input s i 0) :
    ∃ t, Steps im s (5*(digits i+1)) (5*(digits i+1)) t ∧ t.pc = 0x2ab0 ∧
      Input t i (digits i+1) ∧ t.getReg .x7 = lastDigit i ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨h1,h2,h3,h4⟩ := boundaries i hi
  have run : ∀ n ≤ digits i, ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = 0x2a9c ∧
      Input t i n ∧ ∀ q, t.getMem q = s.getMem q := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,fun _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨u,su,up,ru,mu⟩ := ih (by omega)
      obtain ⟨v,uv,vp,rv,_,mv⟩ := oneDigit hc up (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
      rw [h3 n hn,if_pos rfl] at vp
      rw [Nat.mul_succ]
      exact ⟨v,su.trans uv,vp,rv,fun q => (mv q).trans (mu q)⟩
  obtain ⟨u,su,up,ru,mu⟩ := run _ le_rfl
  obtain ⟨v,uv,vp,rv,v7,mv⟩ := oneDigit hc up (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
  rw [h4,if_neg (by decide)] at vp
  rw [Nat.mul_succ]
  exact ⟨v,su.trans uv,vp,rv,v7,fun q => (mv q).trans (mu q)⟩

def WrittenRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = row j

theorem dispatch (hc : CodeAt im 0x2a94 vlateCode) (hb : CodeAt im 0x1430 patchB)
    (hp : s.pc = 0x2ab0) (hi : i < 104) (r : Input s i (digits i+1))
    (h7 : s.getReg .x7 = lastDigit i) (w : WrittenRows s i) :
    ∃ t, Steps im s (dispatchCost i) (dispatchCost i) t ∧ t.pc = 0x20d4 ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffd10 + start (i+1)) ∧ t.getReg .x28 = row i ∧
      ∀ q, t.getMem q = s.getMem q := by
  have h8 : s.getReg .x8 = W (0xfffd10 + start (i+1)) := by
    rw [r.src,← Nat.add_assoc (start i),(boundaries i hi).1]
  let u := dispatchV.res.toState s
  have su := symRun_sound dispatchV (CodeAt.sub hc 7 2 (by decide)) s hp trivial
  have up : u.pc = if plain i then 0x20d4 else 0x2ab8 := by
    change (if BitVec.ult (s.getReg .x5 + 92#64) (s.getReg .x7) then 0x20d4#64 else 0x2ab8#64) = _
    rw [r.val,h7]
    rfl
  have uv : u.getReg .x28 = encoded i := by
    change s.getReg .x5 + 92#64 = _
    rw [r.val]; rfl
  have ok := values i hi
  unfold dispatchCost
  split
  next h =>
    rw [if_pos h] at ok up
    exact ⟨u,su,up,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,uv.trans ok,fun _ => rfl⟩
  next h =>
    rw [if_neg h] at ok up
    obtain ⟨lt,addr,out⟩ := ok
    have a : (u.getReg .x28 <<< 3) + u.getReg .x9 = W (0xfffa70 + 8*refIndex i) := by
      rw [uv,show u.getReg .x9 = _ from r.dst,addr]
    let v := copyV.res.toState u
    have hvalid : accessValid ((u.getReg .x28 <<< 3) + u.getReg .x9 + 0#64) 8 = true := by
      rw [a]
      exact safeWord (off := 0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega)
    have step := symRun_sound copyV (CodeAt.sub hc 9 4 (by decide)) u up (by exact hvalid)
    have vv : v.getReg .x28 = row (refIndex i) := by
      change u.getMem ((u.getReg .x28 <<< 3) + u.getReg .x9) = _
      rw [a]
      exact w _ lt
    have vp : v.pc = if bump i then 0x2ac8 else 0x20d4 := by
      change (if (s.getReg .x7 != s.getReg .x30) then 0x20d4#64 else 0x2ac8#64) = _
      rw [h7,r.tag]
      simp only [bne, bump, Bool.not_eq_true']
      by_cases b : (lastDigit i == 0xffffffffffffffa3#64) = true
      · simp only [b, Bool.true_eq_false, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr b, Bool.false_eq_true, ↓reduceIte]; rfl
    split
    next b =>
      rw [if_pos b] at out vp
      let x := hopV.res.toState v
      have vx := symRun_sound hopV (CodeAt.sub hc 13 1 (by decide)) v vp trivial
      have xt := symRun_sound incV hb x rfl trivial
      refine ⟨_,((su.trans step).trans vx).trans xt,rfl,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,?_,fun _ => rfl⟩
      change v.getReg .x28 + s.getReg .x29 = _
      rw [vv,r.inc,out]
    next b =>
      rw [if_neg b] at out vp
      exact ⟨v,su.trans step,vp,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,vv.trans out,fun _ => rfl⟩

theorem writeRow (hc : CodeAt im 0x20d4 vendCode) (hp : s.pc = 0x20d4)
    (hi : i < 104) (r : Fixed s i) (hv : s.getReg .x28 = row i)
    (w : WrittenRows s i) (h8 : s.getReg .x8 = W (0xfffd10 + start (i+1))) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i+1 < 104 then 0x2a98 else 0x20e0) ∧
      Fixed t (i+1) ∧ t.getReg .x8 = W (0xfffd10 + start (i+1)) ∧ WrittenRows t (i+1) ∧
      MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  let t := storeV.res.toState s
  have st := symRun_sound storeV (CodeAt.sub hc 0 3 (by decide)) s hp (by
    change accessValid (s.getReg .x9 + 0#64) 8 = true
    rw [r.dst]
    exact safeWord (off := 0) (by omega) (by decide) (by omega))
  have dn : s.getReg .x9 + 8#64 = W (0xfffa70 + 8*(i+1)) := by
    rw [r.dst, Nat.mul_succ,← Nat.add_assoc]
    exact bv_ofNat_add _ 8
  have f : MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t := by
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply region s _ .x9 r.dst (len:=8) (by omega)
    intro kv hk
    simp only [storeV.res,List.mem_singleton] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩
  refine ⟨t,st,?_,⟨dn,r.inc,r.tag,r.stop⟩,h8,?_,f⟩
  · change (if BitVec.ult (s.getReg .x9 + 8#64) (s.getReg .x31) then 0x2a98#64 else 0x20e0#64) = _
    rw [dn,r.stop,BitVec.ult, bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  · intro j hj
    by_cases eq : j = i
    · subst j
      simp only [t,Result.toState_getMem,storeV.res,memEval,Addr.eval,E.eval,r.dst,hv,BitVec.add_zero,if_true]
    · exact (read_away f (by omega) (.inl (by omega))).trans (w j (by omega))

theorem runRows (hc : CodeAt im 0x2a94 vlateCode) (hb : CodeAt im 0x1430 patchB)
    (he : CodeAt im 0x20d4 vendCode) (hp : s.pc = 0x2a98) (r : Fixed s 0)
    (src : s.getReg .x8 = W 0xfffd10) (ld : DataAt stream 0xfffe70 s) :
    ∃ t, Steps im s 2258 2258 t ∧ t.pc = 0x20e0 ∧ t.getReg .x9 = W 0xfffdb0 ∧
      DataAt rows 0xfffa70 t ∧ MemEqOutside [(0xfffa70,0xfffdb0)] s t := by
  have run : ∀ i ≤ 104, ∃ t, Steps im s (bill i) (bill i) t ∧
      t.pc = (if i < 104 then 0x2a98 else 0x20e0) ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffd10 + start i) ∧ WrittenRows t i ∧
      MemEqOutside [(0xfffa70,0xfffa70+8*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,src,fun _ h => by omega,fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,ru,u8,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 104 from hi)] at up
      have lu := keep ld fu (by rw [slen];decide) (.inr (by omega))
      let v := resetV.res.toState u
      have uv := symRun_sound resetV (CodeAt.sub hc 1 1 (by decide)) u up trivial
      have rv : Input v i 0 := ⟨⟨ru.dst,ru.inc,ru.tag,ru.stop⟩,u8,rfl⟩
      obtain ⟨a,va,ap,ra,a7,ma⟩ := readRow hc (s:=v) rfl (fun j hj => lu j hj) hi rv
      obtain ⟨b,ab,bp,rb,b8,b28,mb⟩ := dispatch hc hb ap hi ra a7
        (fun j hj => (ma _).trans (wu j hj))
      obtain ⟨t,bt,tp,rt,t8,wt,ft⟩ := writeRow he bp hi rb b28
        (fun j hj => (mb _).trans ((ma _).trans (wu j hj))) b8
      have fb : MemEqOutside [(0xfffa70,0xfffa70+8*i)] s b :=
        fun q hq => (mb q).trans ((ma q).trans (fu q hq))
      exact ⟨t,su.trans (((uv.trans va).trans ab).trans bt),tp,rt,t8,wt,merge fb ft (by omega) (by omega)⟩
  obtain ⟨t,st,tp,rt,_,wt,ft⟩ := run 104 le_rfl
  rw [bill_eq] at st
  refine ⟨t,st,tp,rt.dst,?_,ft⟩
  intro j hj
  rw [rows_len] at hj
  exact wt j (by omega)

theorem clearEnd (hc : CodeAt im 0x2d44 wipeCode) (hp : s.pc = 0x2d44) :
    ∃ t, Steps im s 224 224 t ∧ t.pc = 0x2d58 ∧ RegsPreserved [.x4,.x28] s t ∧
      ∀ a, t.getMem a = (cleared s).getMem a := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run : ∀ i ≤ 74, ∃ t, Steps im s (2+3*i) (2+3*i) t ∧
      t.pc = (if i < 74 then 0x2d4c else 0x2d58) ∧
      t.getReg .x28 = W (0xfffdb0+8*i) ∧ t.getReg .x4 = W 0x1000000 ∧
      RegsPreserved [.x4,.x28] s t ∧ (∀ j < i, t.getMem (W (0xfffdb0+8*j)) = 0) ∧
      ∀ a, (∀ j < i, a ≠ W (0xfffdb0+8*j)) → t.getMem a = s.getMem a := by
    intro i
    induction i with
    | zero =>
      intro _
      have go := symRun_sound padV (CodeAt.sub hc 0 2 (by decide)) s hp trivial
      refine ⟨_,go,rfl,rfl,rfl,?_,fun _ h => by omega,fun _ _ => rfl⟩
      apply SymState.regsPreserved
      decide
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,u9,u10,ru,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 74 from hi)] at up
      let t := clearV.res.toState u
      have ut := symRun_sound clearV (CodeAt.sub hc 2 3 (by decide)) u up (by
        change accessValid (u.getReg .x28 + 0#64) 8 = true
        rw [u9]
        exact safeWord (off:=0) (by omega) (by decide) (by omega))
      have dn : u.getReg .x28 + 8#64 = W (0xfffdb0 + 8*(i+1)) := by
        rw [u9,Nat.mul_succ,← Nat.add_assoc]
        exact bv_ofNat_add _ 8
      have st : Steps im s (2+3*(i+1)) (2+3*(i+1)) t := by
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact su.trans ut
      have reg : RegsPreserved [.x4,.x28] u t := by apply SymState.regsPreserved;decide
      refine ⟨t,st,?_,dn,u10,fun r h => (reg r h).trans (ru r h),?_,?_⟩
      · change (if (u.getReg .x28 + 8#64 != u.getReg .x4) then 0x2d4c#64 else 0x2d58#64) = _
        simp only [dn,u10,bne_iff_ne,ne_eq,← BitVec.toNat_inj]
        rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
        split_ifs <;> first | rfl | omega
      · intro j hj
        simp only [t,Result.toState_getMem,clearV.res,memEval,Addr.eval,E.eval,u9,BitVec.add_zero]
        split
        · rfl
        · apply wu
          by_contra! h
          have : i = j := by omega
          subst i
          contradiction
      · intro a ha
        simp only [t,Result.toState_getMem,clearV.res,memEval,Addr.eval,E.eval,u9,BitVec.add_zero,
          ha i (by omega),Ne.symm (ha i (by omega)),if_false]
        exact fu a fun j hj => ha j (by omega)
  obtain ⟨t,st,tp,_,_,rt,wt,ft⟩ := run 74 le_rfl
  refine ⟨t,st,tp,rt,?_⟩
  intro a
  simp only [cleared,MachineState.getMem]
  split
  · have eq : a = W (0xfffdb0+8*((a.toNat-0xfffdb0)/8)) := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact eq.symm ▸ wt ((a.toNat-0xfffdb0)/8) (by omega)
  · apply ft
    intro j hj h
    subst a
    simp only [W,bv_ofNat_toNat_of_lt (show 0xfffdb0+8*j < 2^64 by omega)] at *
    omega

def vix (i : Nat) : Nat := if i < 10 then i else if i < 41 then 9 else i-31
def divCost (i : Nat) := if i+1 < 10 then 7 else if i+1 < 41 then 6 else 8
def divBill : Nat → Nat
  | 0 => 0
  | i+1 => divBill i + divCost i

theorem vcell : ∀ i < 43, divCells.getD i 0 = vdivCells.getD (vix i) 0 := by decide +kernel
theorem divBill_eq : divBill 43 = 273 := by decide +kernel

structure Dregs (s : MachineState) (i : Nat) : Prop where
  src : s.getReg .x8 = W (0xfffce0 + 4*vix i)
  dst : s.getReg .x9 = W (0xfff7c0 + 16*i)
  stop : s.getReg .x10 = W 0xfffa70
  lo : s.getReg .x11 = W 0xfff860
  hi : s.getReg .x12 = W 0xfffa50

theorem divNext (hc : CodeAt im 0x1ec0 vmidCode) (hi : i < 43)
    (hp : s.pc = if i+1 < 10 then 0x1ed8 else 0x1ed4)
    (hx : s.getReg .x8 = W (0xfffce0 + 4*vix i))
    (hd : s.getReg .x9 = W (0xfff7c0 + 16*(i+1)))
    (he : s.getReg .x10 = W 0xfffa70) (hl : s.getReg .x11 = W 0xfff860)
    (hh : s.getReg .x12 = W 0xfffa50) :
    ∃ t, Steps im s (divCost i - 5) (divCost i - 5) t ∧
      t.pc = (if i+1 < 43 then 0x1ec0 else 0x1ee0) ∧ Dregs t (i+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have adv : ∀ u : MachineState, u.pc = 0x1ed8 →
      u.getReg .x8 = W (0xfffce0 + 4*vix i) →
      u.getReg .x9 = W (0xfff7c0+16*(i+1)) → u.getReg .x10 = W 0xfffa70 →
      u.getReg .x11 = W 0xfff860 → u.getReg .x12 = W 0xfffa50 →
      vix (i+1) = vix i + 1 →
      ∃ t, Steps im u 2 2 t ∧ t.pc = (if i+1 < 43 then 0x1ec0 else 0x1ee0) ∧
        Dregs t (i+1) ∧ ∀ q, t.getMem q = u.getMem q := by
    intro u up u8 u9 u10 u11 u12 shift
    have go := symRun_sound advV (CodeAt.sub hc 6 2 (by decide)) u up trivial
    refine ⟨_,go,?_,⟨?_,u9,u10,u11,u12⟩,fun _ => rfl⟩
    · change (if u.getReg .x9 != u.getReg .x10 then 0x1ec0#64 else 0x1ee0#64) = _
      simp only [u9,u10,bne_iff_ne,ne_eq,← BitVec.toNat_inj]
      rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
      split_ifs <;> first | rfl | omega
    · change u.getReg .x8 + 4#64 = _
      rw [u8,shift,Nat.mul_succ,← Nat.add_assoc]
      exact bv_ofNat_add _ 4
  unfold divCost
  split
  next h =>
    rw [if_pos h] at hp
    exact adv s hp hx hd he hl hh (by unfold vix;split_ifs <;> omega)
  next h =>
    rw [if_neg h] at hp
    let u := testV.res.toState s
    have su := symRun_sound testV (CodeAt.sub hc 5 1 (by decide)) s hp trivial
    have up : u.pc = if i+1 < 41 then 0x1ec0 else 0x1ed8 := by
      change (if BitVec.ult (s.getReg .x9) (s.getReg .x12) then 0x1ec0#64 else 0x1ed8#64) = _
      rw [hd,hh,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    split
    next h' =>
      rw [if_pos h'] at up
      rw [if_pos (by omega : i+1 < 43)]
      refine ⟨u,su,up,⟨?_,hd,he,hl,hh⟩,fun _ => rfl⟩
      rw [show vix (i+1) = vix i by unfold vix;split_ifs <;> omega]
      exact hx
    next h' =>
      rw [if_neg h'] at up
      obtain ⟨t,ut,tp,rt,mt⟩ := adv u up hx hd he hl hh (by unfold vix;split_ifs <;> omega)
      exact ⟨t,su.trans ut,tp,rt,fun q => mt q⟩

def DivRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfff7c0+16*j)) = (divCells.getD j 0).zeroExtend 64 ∧
    s.getMem (W (0xfff7c0+16*j+8)) = 0

theorem divBody (hc : CodeAt im 0x1ec0 vmidCode) (hi : i < 43)
    (hp : s.pc = 0x1ec0) (r : Dregs s i) (w : DivRows s i)
    (ld : DataAt (serial vdivCells) 0xfffce0 s) :
    ∃ t, Steps im s (divCost i) (divCost i) t ∧
      t.pc = (if i+1 < 43 then 0x1ec0 else 0x1ee0) ∧ Dregs t (i+1) ∧ DivRows t (i+1) ∧
      MemEqOutside [(0xfff7c0+16*i,0xfff7c0+16*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hk : vix i < 12 := by unfold vix; split_ifs <;> omega
  have c := (serial_iff vdivCells (a:=0xfffce0) (by decide)
    (by rw [hvdiv];decide) (by rw [hvdiv])).mp ld
  have val : read s (0xfffce0 + 4*vix i) = divCells.getD i 0 := by
    have idx : vix i < vdivCells.length := by rw [hvdiv]; exact hk
    rw [vcell i hi,c _ idx,List.getD_eq_getElem _ _ idx]
  have hf : fetch im s = some (.base (.LWU .x5 .x8 0#12)) :=
    (CodeAt.fetch_at hc 0 0x00046283#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + 0#64 = W (0xfffce0+4*vix i) := by
    rw [r.src,BitVec.add_zero]
  have hv : accessValid (W (0xfffce0+4*vix i)) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setReg .x5 ((divCells.getD i 0).zeroExtend 64)).setPC 0x1ec4
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 0#12 = 0#64 from rfl,a,hv,if_true,hp,u,← val,read]
    rfl
  have u9 : u.getReg .x9 = W (0xfff7c0+16*i) := r.dst
  let v := divV.res.toState u
  have uv := symRun_sound divV (CodeAt.sub hc 1 4 (by decide)) u rfl (by
    simp only [Result.obligs,divV.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u9,W]
    repeat' first | apply And.intro | apply safeWord <;> first | decide | omega)
  have dn : u.getReg .x9 + 16#64 = W (0xfff7c0+16*(i+1)) := by
    rw [u9,Nat.mul_succ,← Nat.add_assoc]
    exact bv_ofNat_add _ 16
  have vp : v.pc = if i+1 < 10 then 0x1ed8 else 0x1ed4 := by
    change (if BitVec.ult (u.getReg .x9 + 16#64) (s.getReg .x11) then 0x1ed8#64 else 0x1ed4#64) = _
    rw [dn,r.lo,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have f : MemEqOutside [(0xfff7c0+16*i,0xfff7c0+16*(i+1))] s v := by
    rw [Nat.mul_succ,← Nat.add_assoc]
    change MemEqOutside _ u v
    apply region u _ .x9 u9 (len:=16) (by omega)
    intro kv hk'
    simp only [divV.res,List.mem_cons,List.not_mem_nil,or_false] at hk'
    rcases hk' with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  obtain ⟨t,vt,tp,rt,mt⟩ := divNext hc hi vp r.src dn r.stop r.lo r.hi
  have st : Steps im s (divCost i) (divCost i) t := by
    have total := (su.trans uv).trans vt
    have n : 1+divV.res.steps+(divCost i - 5) = divCost i := by
      change 1+4+(divCost i-5) = _
      unfold divCost
      split_ifs <;> decide
    change Steps im s (1+divV.res.steps+(divCost i-5)) (1+divV.res.steps+(divCost i-5)) t at total
    rwa [n] at total
  refine ⟨t,st,tp,rt,?_,fun q hq => (mt q).trans (f q hq)⟩
  intro j hj
  rw [mt,mt]
  by_cases eq : j = i
  · subst j
    have ne : W (0xfff7c0+16*i) ≠ W (0xfff7c0+16*i+8) := by
      rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    have add : W (0xfff7c0+16*i) + 8#64 = W (0xfff7c0+16*i+8) := bv_ofNat_add _ 8
    simp only [v,Result.toState_getMem,divV.res,memEval,Addr.eval,E.eval,u9,BitVec.add_zero,
      add,ne,Ne.symm ne,if_true,if_false]
    exact ⟨rfl,rfl⟩
  · rw [read_away f (by omega) (.inl (by omega)),read_away f (by omega) (.inl (by omega))]
    exact w j (by omega)

theorem divRun (hc : CodeAt im 0x1ec0 vmidCode) (hp : s.pc = 0x1ec0) (r : Dregs s 0)
    (ld : DataAt (serial vdivCells) 0xfffce0 s) :
    ∃ t, Steps im s 273 273 t ∧ t.pc = 0x1ee0 ∧ Dregs t 43 ∧ DataAt (part 17) 0xfff7c0 t ∧
      MemEqOutside [(0xfff7c0,0xfffa70)] s t := by
  have run : ∀ i ≤ 43, ∃ t, Steps im s (divBill i) (divBill i) t ∧
      t.pc = (if i < 43 then 0x1ec0 else 0x1ee0) ∧ Dregs t i ∧ DivRows t i ∧
      MemEqOutside [(0xfff7c0,0xfff7c0+16*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,fun _ h => by omega,fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,ru,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 43 from hi)] at up
      have lu := keep ld fu (by rw [hvdivs];decide) (.inr (by omega))
      obtain ⟨v,uv,vp,rv,wv,fv⟩ := divBody hc hi up ru wu lu
      exact ⟨v,su.trans uv,vp,rv,wv,merge fu fv (by omega) (by omega)⟩
  obtain ⟨t,st,tp,rt,wt,ft⟩ := run 43 le_rfl
  rw [divBill_eq] at st
  refine ⟨t,st,tp,rt,?_,ft⟩
  intro j hj
  rw [hwide] at hj
  rw [div_value j (by omega)]
  obtain ⟨lo,high⟩ := wt (j/2) (by omega)
  split
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2) by omega]; exact lo
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2)+8 by omega]; exact high

theorem vinstall (hM : CodeAt im 0x1ec0 vmidCode) (hE : CodeAt im 0x20d4 vendCode)
    (hLa : CodeAt im 0x2a94 vlateCode) (hH : CodeAt im 0x1084 headH)
    (hA : CodeAt im 0x13c0 patchA) (hB : CodeAt im 0x1430 patchB)
    (hp : s.pc = 0x1084) (hx11 : s.getReg .x11 = W 0xfffe70) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (zero : s.getMem 0xfff7b8 = 0) (ld : DataAt vpacked 0xfffce0 s) :
    ∃ t, Steps im s 2546 2546 t ∧ t.pc = 0x20e0 ∧ DataAt layout 0xfff7b0 (cleared t) ∧
      MemEqOutside [(0xfff7b0,0xfffdb0)] s t := by
  unfold vpacked at ld
  obtain ⟨d,p⟩ := DpBoot.split_data (b:=0xfffd10) ld (by rw [hvdivs]) (by rw [hvdivs])
  change DataAt (CwGen.packet ++ stream) 0xfffd10 s at p
  obtain ⟨_,m⟩ := DpBoot.split_data (b:=0xfffe70) p (by rw [CwGen.packet_len]) (by rw [CwGen.packet_len])
  let u := limitV.res.toState s
  have su := symRun_sound limitV hH s hp (by
    simp only [Result.obligs,limitV.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx11,hx9]
    decide)
  let v := argsV.res.toState u
  have uv := symRun_sound argsV hA u rfl trivial
  have fv : MemEqOutside [(0xfff7b0,0xfff7c0)] s v := by
    change MemEqOutside _ s u
    apply region s _ .x9 hx9 (len:=16) (by decide)
    intro kv hk
    simp only [limitV.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    exact ⟨0,by decide,rfl⟩
  have top : DataAt (part 16) 0xfff7b0 v := by
    intro i hi
    rw [htop] at hi
    change u.getMem _ = _
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;>
      simp only [u,Result.toState_getMem,limitV.res,memEval,Addr.eval,E.eval,BinOp.eval,hx9,hx11,BitVec.add_zero]
    · rfl
    · exact zero
  have rv : Dregs v 0 := by
    constructor <;> simp only [v,u,Result.toState_getReg,argsV.res,limitV.res,RegFile.get,
      E.eval,BinOp.eval,hx9,hx11] <;> rfl
  obtain ⟨a,va,ap,ra,divs,fa⟩ := divRun hM (s:=v) rfl rv
    (keep d fv (by rw [hvdivs];decide) (.inr (by decide)))
  let b := setupV.res.toState a
  have ab := symRun_sound setupV (CodeAt.sub hM 8 4 (by decide)) a ap trivial
  let c := endV.res.toState b
  have bc := symRun_sound endV (CodeAt.sub hLa 0 1 (by decide)) b rfl trivial
  have rc : Fixed c 0 := by
    refine ⟨ra.dst,rfl,rfl,?_⟩
    change a.getReg .x9 + 832#64 = _
    rw [ra.dst]
    rfl
  have fc : MemEqOutside [(0xfff7c0,0xfffa70)] v c := fun q hq => fa q hq
  have mc := keep m (merge fv fc (by decide) (by decide)) (by rw [slen];decide) (.inr (by decide))
  obtain ⟨e,ce,ep,e9,rowsE,fe⟩ := runRows hLa hB hE (s:=c) rfl rc ra.src mc
  have fvt := merge fc fe (by decide) (by decide)
  have zrows := cleared_keep rowsE (by rw [rows_len])
  have zdivs := cleared_keep (keep divs fe (by rw [hwide];decide) (.inl (by rw [hwide]))) (by rw [hwide];decide)
  have ztop := cleared_keep (keep top fvt (by rw [htop];decide) (.inl (by rw [htop]))) (by rw [htop];decide)
  have zeros : DataAt (List.replicate 592 0) 0xfffdb0 (cleared e) := by
    intro i hi
    rw [List.length_replicate] at hi
    rw [List.drop_replicate,List.take_replicate,min_eq_left (by omega)]
    simp only [cleared,MachineState.getMem,bv_ofNat_toNat_of_lt (show 0xfffdb0+8*i < 2^64 by omega),if_pos (by omega : 0xfffdb0 ≤ 0xfffdb0+8*i ∧ 0xfffdb0+8*i < 0x1000000 ∧ (0xfffdb0+8*i)%8 = 0)]
    rfl
  have j := joinData zrows zeros (by rw [rows_len]) (by rw [rows_len])
  have k := joinData zdivs j (by rw [hwide]) (by rw [hwide])
  refine ⟨e,(((((su.trans uv).trans va).trans ab).trans bc).trans ce),ep,?_,
    merge fv fvt (by decide) (by decide)⟩
  have out := joinData ztop k (by rw [htop]) (by rw [htop])
  simpa only [rows,layout,List.append_assoc] using out

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- Yukon Y1: the verifier's stored rank part at 0xfffcd0 includes masks, twelve divisor cells,
the count packet, descriptors, encoded rows and suffix ops. -/
def vsgCompact := masks ++ Tail.vpacked

abbrev Tail.vearlyCode := CwGen.vend

def vsgCode := CwGen.coreCode

theorem vsgCompact_len : vsgCompact.length = 815 := by
  rw [vsgCompact,List.length_append,masks_len,Tail.vlen]

theorem vsgCode_len : vsgCode.length = 74 := CwGen.coreCode_len

theorem vsg_install (hc : CodeAt im pc vsgCode) (hM : CodeAt im 0x1ec0 Tail.vmidCode) (hE : CodeAt im 0x20d4 Tail.vendCode)
    (hEa : CodeAt im 0x2824 Tail.vearlyCode) (hLa : CodeAt im 0x2a94 Tail.vlateCode) (hH : CodeAt im 0x1084 Tail.headH) (hA : CodeAt im 0x13c0 Tail.patchA)
    (hB : CodeAt im 0x1430 Tail.patchB) (hpc : pc = 0x2b8c) (hp : s.pc = pc)
    (hx2 : s.getReg .x2 = 0xfffd24#64) (hx9 : s.getReg .x9 = 0xffcf70#64)
    (blank : CwGen.Clean s 0xffcf80)
    (zero : s.getMem 0xfff7b8 = 0) (d : DataAt vsgCompact 0xfffcd0 s) :
    ∃ t, Steps im s 25924 25924 t ∧ t.pc = 0x20e0 ∧ DataAt DpBoot.fixedTail 0xffcf70 (cleared t) ∧
      MemEqOutside [(0xffcf70,0xfffdb0)] s t := by
  subst pc
  rw [vsgCompact] at d
  obtain ⟨m,y⟩ := DpBoot.split_data (b:=0xfffce0) d (by rw [masks_len]) (by rw [masks_len])
  have yz := y
  unfold Tail.vpacked at yz
  obtain ⟨_,z⟩ := DpBoot.split_data (b:=0xfffd10) yz (by rw [Tail.hvdivs]) (by rw [Tail.hvdivs])
  change DataAt (CwGen.packet ++ Tail.stream) 0xfffd10 s at z
  obtain ⟨x,_⟩ := DpBoot.split_data (b:=0xfffe70) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx11,tx9⟩ :=
    CwGen.cw_install_core hc hEa hp hx2 hx9 blank m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.vlen];decide) (by right;decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.vinstall hM hE hLa hH hA hB tp tx11 tx9 ((ft _ (by decide)).trans zero) ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData (cleared_keep vd (by rw [ranks_len];decide)) vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v,st.trans tv,?_,joinData (cleared_keep vm (by rw [masks_len];decide)) vxy (by rw [masks_len]) (by rw [masks_len]),?_⟩
  · exact vp
  · exact fun q hq => (Tail.merge ft vf (by decide) (by decide) q hq)

end ShrincsGolfCandidate.S2769.Machine.RankBoot
