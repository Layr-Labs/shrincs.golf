-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: rank prefix at 0xfffd28 and +275 steps; idea: yukonautominer, submission ec8429a8)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): synthSteps 82542 -> 94978
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `vsg_install` takes the fold pieces; synthSteps 82540 -> 82542
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): `vsg_install` takes the last block; synthSteps 82539 -> 82540
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): `vsg_install` takes the moved block
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the fold table generator (`FoldGen` sections 1-10, unchanged, from `FoldGen.lean`) sits at the end of this file.
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): `restore` starts with the fold tables in place (no fold stream): 82,539 steps.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the table synthesis takes 86,044 steps (was 106,830).
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the rank install takes 25,884 steps (2 more); the start-up 2 more.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the rank install takes 25,882 steps (3 more); the start-up 3 more.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the restore starts at the prepare words at 0x1c70; the start-up takes 2 more steps.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the start-up jumps to the handoff at 0x18d0 (one more step, 106,823).
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): the verifier's rank part is at 0xfffd48; `RankBoot.vsg_install` takes 25,879 steps: synthSteps 106,822; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): the verifier's rank part is at 0xfffc78; `RankBoot.vsg_install` takes 24,291 steps: synthSteps 105,234; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): the verifier's rank part is at 0xfffc20; `RankBoot.vsg_install` takes 24,297 steps: synthSteps 105,240; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): the fold stream (0xfff630) and the verifier's rank part (`RankBoot.vsgCompact`, 0xfffba0) are separate inputs; the rank tables come from `RankBoot.vsg_install` (24,306 steps): synthSteps 105,310 -> 105,249; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the decoded fold stream starts at 0xfff630 and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfffb20; the rank tables come from PR 996's generator (`RankBoot.sg_install`, 24,367 steps for 22,699) and the quad loop is 2,640 steps shorter: synthSteps 106,282 -> 105,310.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. The short verifier restores the flat layout before reading the signature.
import ShrincsGolfCandidate.Match.Machine.VdpJoin
import ShrincsGolfCandidate.Match.Machine.FoldSpec

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open DpBoot (tables fixedTail split_data table_bytes tail_len)

variable {im : Image} {s t : MachineState}

abbrev synthSteps := 88345

theorem restore (h : Schedule im) (hp : s.pc = 0x1bb8)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr 0) (blank : RankBoot.CwGen.Clean s 0xffcf80)
    (empty : Blank s) (pre0 : DataAt FoldStream.dst 0xff3c90 s)
    (zero : s.getMem 0xfff7b8 = 0) (end0 : DataAt RankBoot.vsgCompact 0xfffcd0 s) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x20e4 ∧
      t.getReg .x1 = 0x1004 ∧ t.getReg .x2 = 0xfa0000 ∧
      DataAt (FoldStream.dst ++ tables ++ fixedTail) 0xff3c90 (cleared t) ∧
      MemEqOutside [(0xfe05f0,0xfffdb0)] s t := by
  have len := FoldStream.dst_len
  obtain ⟨u,su,up,ur,ud,uz,pad,zr,pref,u2,u7,um⟩ := copy_prefix h hp empty pre0
  have us := stream_keep hs (t:=u) (fun x hx => um x (by simp [scratch];omega))
  obtain ⟨v,uv,vp,v2,v9,vd,vm⟩ := tables_run h up ur ud us (u2.trans h2) u7 uz pad zr
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.vsgCompact 0xfffcd0 v := by
    apply keep_data end0 _ (by rw [RankBoot.vsgCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  have clean : RankBoot.CwGen.Clean v 0xffcf80 := by
    intro i ha lo hi
    have h := blank i ha lo hi
    unfold RankBoot.read MachineState.getWord32 at h ⊢
    rw [together _ (by simp only [List.forall_mem_singleton,alignToDword_toNat];rw [bv_ofNat_toNat_of_lt (by omega)];omega)]
    exact h
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.vsg_install h.ranks h.mid h.fin h.early h.late h.headH h.patchA h.patchB rfl vp v2 v9 clean ((together _ (by decide)).trans zero) packed
  have wj := symRun_sound handoffJBlock h.handoffJ w wp trivial
  have wt := symRun_sound handoffBlock h.handoff (handoffJBlock.res.toState w) rfl trivial
  have saved : DataAt (FoldStream.dst ++ tables) 0xff3c90 w := by
    apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
    intro x _ hi
    rw [List.length_append,len,table_bytes] at hi
    exact wf x (by simp;omega)
  have frame : MemEqOutside [(0xfe05f0,0xfffdb0)] s w := by
    intro x hx
    simp at hx
    exact (wf x (by simp;omega)).trans (together x (by simp;omega))
  have a := joinData (cleared_keep saved (by rw [List.length_append,len,table_bytes];decide)) fin (by rw [List.length_append,len,table_bytes])
    (by rw [List.length_append,len,table_bytes])
  exact ⟨_,(((su.trans uv).trans vw).trans wj).trans wt,rfl,rfl,rfl,a,frame⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp

/-! # Fold table generator (`FoldGen`, sections 1-10; moved here by Yukon V-t, text unchanged)

Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a); Yukon link A2 and later edits as in `FoldGen.lean`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FoldGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

abbrev W := BitVec.ofNat 64

namespace BootNtt
theorem Steps.of_jal_reg {im : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch im s = some (.base (.JAL rd off))) :
    Steps im s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jalr_reg {im : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch im s = some (.base (.JALR .x0 rs1 0#12))) :
    Steps im s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

end BootNtt

def tabCode : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]

theorem tabCode_length : tabCode.length = 28 := rfl

/-- The routine's row loops: everything before the final zero store (Yukon X8; Yukon EV). -/
def tabBody : List (BitVec 32) := tabCode.take 25

theorem tabBody_of {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) : CodeAt im pc tabBody := by
  have h := CodeAt.sub hc 0 25 (by decide)
  rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h

abbrev proCode : List (BitVec 32) := (tabCode.drop 0).take 1
abbrev spCode : List (BitVec 32) := (tabCode.drop 2).take 1
abbrev rowACode : List (BitVec 32) := (tabCode.drop 4).take 5
abbrev cellACode : List (BitVec 32) := (tabCode.drop 9).take 10
abbrev cellBCode : List (BitVec 32) := (tabCode.drop 20).take 3
abbrev tailCode : List (BitVec 32) := (tabCode.drop 23).take 2
abbrev finCode : List (BitVec 32) := (tabCode.drop 26).take 1

shrincs_block proBlock := symRun {} proCode 0x1000#64 1
shrincs_block spBlock := symRun {} spCode 0x1000#64 1
shrincs_block rowABlock := symRun {} rowACode 0x1000#64 5
shrincs_block cellABlock := symRun {} cellACode 0x1000#64 10
shrincs_block cellBBlock := symRun {} cellBCode 0x1000#64 3
shrincs_block tailBlock := symRun {} tailCode 0x1000#64 2
shrincs_block finBlock := symRun {} finCode 0x1000#64 1

def qNext (m q e : Nat) : Nat := (q % m + 1 + e % 16) % 16
def mNext (M q : Nat) : Nat := M ||| 32768 * 2 ^ q
def cellVal (q M : Nat) : Nat := (q * 72 + M) % 2 ^ 32

def cellsFrom (m : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, e, q, M =>
    cellVal (qNext m q e) (mNext M (qNext m q e)) :: cellsFrom m n (e / 16) (qNext m q e) (mNext M (qNext m q e))

def rowCells (m w e : Nat) : List Nat := 0 :: cellsFrom m (w - 1) e 0 13760

def tabCells (m w : Nat) (ds : List Nat) : List Nat := ds.flatMap (rowCells m w) ++ [0]

theorem cellsFrom_length (m : Nat) : ∀ n e q M, (cellsFrom m n e q M).length = n
  | 0, _, _, _ => rfl
  | n + 1, e, q, M => by rw [cellsFrom, List.length_cons, cellsFrom_length m n]

theorem rowCells_length (m w e : Nat) (hw : 1 ≤ w) : (rowCells m w e).length = w := by
  rw [rowCells, List.length_cons, cellsFrom_length]; omega

def w32 (s : MachineState) (a : Nat) : Nat := (s.getWord32 (W a)).toNat

theorem extract_replace (w : Word) (v : BitVec 32) (k j : Nat) (hk : k < 2) (hj : j < 2) :
    extractWord32 (replaceWord32 w k v) j = if j = k then v else extractWord32 w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [extractWord32, replaceWord32, hi, show i < 64 by omega, show 32 + i < 64 by omega,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth] <;>
    first | omega | (intro h1; (first | (intro h2; exfalso; revert h2) | skip); clear h1; interval_cases i <;> decide +revert)

theorem extract_toNat (w : Word) (j : Nat) (hj : j < 2) :
    (extractWord32 w j).toNat = w.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [extractWord32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl

theorem align_toNat {a : Nat} (ha : a < 2 ^ 64) : (alignToDword (W a)).toNat = a - a % 8 := by
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt ha]

theorem w32_def (s : MachineState) {a : Nat} (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    w32 s a = (s.getMem (W (a - a % 8))).toNat / 2 ^ (32 * (a % 8 / 4)) % 2 ^ 32 := by
  have hm := mem24
  unfold w32 MachineState.getWord32
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega), extract_toNat _ _ (by omega)]
  congr 4
  apply BitVec.eq_of_toNat_eq
  rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]

theorem w32_setWord32 (s : MachineState) {p a : Nat} (v : BitVec 32) (hp : p % 4 = 0)
    (hpz : p + 4 ≤ MEMORY_BYTES) (ha : a % 4 = 0) (haz : a + 4 ≤ MEMORY_BYTES) :
    w32 (s.setWord32 (W p) v) a = if a = p then v.toNat else w32 s a := by
  have hm := mem24
  unfold w32 MachineState.getWord32 MachineState.setWord32
  simp only [byteOffset_eq, bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show p < 2 ^ 64 by omega)]
  by_cases h : alignToDword (W a) = alignToDword (W p)
  · rw [h, MachineState.getMem_setMem_eq, extract_replace _ _ _ _ (by omega) (by omega)]
    have e := congrArg BitVec.toNat h
    rw [align_toNat (by omega), align_toNat (by omega)] at e
    by_cases hap : a = p
    · subst hap; simp
    · rw [if_neg (by omega), if_neg hap]
  · rw [MachineState.getMem_setMem_ne h]
    have : a ≠ p := fun e => h (by rw [e])
    rw [if_neg this]

theorem key_setWord32 (s : MachineState) {p : Nat} (v : BitVec 32) (hp : p < 2 ^ 64) (k : Word)
    (hk : k.toNat ≠ p - p % 8) : (s.setWord32 (W p) v).getMem k = s.getMem k := by
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro e
  apply hk
  rw [e, align_toNat hp]

theorem half_w32 (s : MachineState) {h : Nat} (hh : h % 2 = 0) (hz : h + 2 ≤ MEMORY_BYTES) :
    (s.getHalfword (W h)).toNat = w32 s (h - h % 4) / 2 ^ (16 * (h % 4 / 2)) % 2 ^ 16 := by
  have hm := mem24
  rw [w32_def s (by omega) (by omega)]
  unfold MachineState.getHalfword extractHalfword
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]
  have e1 : alignToDword (W h) = W (h - h % 4 - (h - h % 4) % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [e1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize (s.getMem (W (h - h % 4 - (h - h % 4) % 8))).toNat = x
  have hx : h % 8 / 2 = 2 * ((h - h % 4) % 8 / 4) + h % 4 / 2 := by omega
  rw [hx, show (2 * ((h - h % 4) % 8 / 4) + h % 4 / 2) * 16 =
      32 * ((h - h % 4) % 8 / 4) + 16 * (h % 4 / 2) by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize x / 2 ^ (32 * ((h - h % 4) % 8 / 4)) = y
  rcases (by omega : h % 4 / 2 = 0 ∨ h % 4 / 2 = 1) with e | e <;> rw [e]
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 16 ∣ 2 ^ 32 by decide)]
  · rw [show (2 : Nat) ^ 32 = 2 ^ (16 * 1) * 2 ^ 16 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem dword_w32 (s : MachineState) {q : Nat} (hq : q % 8 = 0) (hz : q + 8 ≤ MEMORY_BYTES) :
    s.getMem (W q) = W (w32 s q + 2 ^ 32 * w32 s (q + 4)) := by
  have hm := mem24
  rw [w32_def s (by omega) (by omega), w32_def s (by omega) (by omega)]
  rw [show q - q % 8 = q by omega, show q + 4 - (q + 4) % 8 = q by omega,
    show q % 8 / 4 = 0 by omega, show (q + 4) % 8 / 4 = 1 by omega]
  apply BitVec.eq_of_toNat_eq
  have hx := (s.getMem (W q)).isLt
  generalize (s.getMem (W q)).toNat = x at hx
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have := Nat.mod_add_div x (2 ^ 32)
  have h2 : x / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  omega

theorem step_lhu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LHU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 a) (ha : a % 2 = 0) (hz : a + 2 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  exact Steps.step hf step (Steps.refl _)

theorem step_sw {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SW rs1 rs2 off))) {p v : Nat}
    (addr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 p) (val : s.getReg rs2 = BitVec.ofNat 64 v)
    (ha : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
    have e : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq
      simp
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc, val, e]
  exact Steps.step hf step (Steps.refl _)

structure Wrote (s t : MachineState) (base : Nat) (cs : List Nat) : Prop where
  cells : ∀ g < cs.length, w32 t (base + 4 * g) = cs.getD g 0
  out : ∀ a, a % 4 = 0 → a + 4 ≤ MEMORY_BYTES → (a < base ∨ base + 4 * cs.length ≤ a) → w32 t a = w32 s a
  keys : ∀ k : Word, (k.toNat < base - base % 8 ∨ base + 4 * cs.length ≤ k.toNat) → t.getMem k = s.getMem k

theorem w32_congr {t u : MachineState} (h : ∀ k, u.getMem k = t.getMem k) (a : Nat) : w32 u a = w32 t a := by
  unfold w32 MachineState.getWord32
  rw [h]

theorem Wrote.nil (s : MachineState) (base : Nat) : Wrote s s base [] :=
  ⟨fun g hg => absurd hg (by simp), fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Wrote.congr {s t u : MachineState} {base : Nat} {cs : List Nat} (w : Wrote s t base cs)
    (h : ∀ k, u.getMem k = t.getMem k) : Wrote s u base cs :=
  ⟨fun g hg => (w32_congr h _).trans (w.cells g hg),
   fun a ha hz ho => (w32_congr h _).trans (w.out a ha hz ho),
   fun k hk => (h k).trans (w.keys k hk)⟩

theorem Wrote.one (s : MachineState) {p v : Nat} (hp : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) (hv : v < 2 ^ 32) :
    Wrote s (s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)) p [v] := by
  have hm := mem24
  refine ⟨fun g hg => ?_, fun a ha haz ho => ?_, fun k hk => ?_⟩
  · have : g = 0 := by simpa using hg
    subst this
    rw [Nat.mul_zero, Nat.add_zero, w32_setWord32 s _ hp hz hp hz, if_pos rfl]
    simp; omega
  · rw [w32_setWord32 s _ hp hz ha haz, if_neg (by simp at ho; omega)]
  · exact key_setWord32 s _ (by omega) k (by simp at hk; omega)

theorem Wrote.append {s t u : MachineState} {base : Nat} {cs ds : List Nat}
    (w1 : Wrote s t base cs) (w2 : Wrote t u (base + 4 * cs.length) ds) (hb : base % 4 = 0)
    (hz : base + 4 * (cs.length + ds.length) ≤ MEMORY_BYTES) :
    Wrote s u base (cs ++ ds) := by
  refine ⟨fun g hg => ?_, fun a ha haz ho => ?_, fun k hk => ?_⟩
  · rw [List.length_append] at hg
    by_cases hgc : g < cs.length
    · rw [w2.out _ (by omega) (by omega) (Or.inl (by omega)), w1.cells g hgc, List.getD_append _ _ _ _ hgc]
    · have h2 := w2.cells (g - cs.length) (by omega)
      rw [show base + 4 * cs.length + 4 * (g - cs.length) = base + 4 * g by omega] at h2
      rw [h2, List.getD_append_right _ _ _ _ (by omega)]
  · rw [List.length_append] at ho
    rw [w2.out a ha haz (by omega), w1.out a ha haz (by omega)]
  · rw [List.length_append] at hk
    rw [w2.keys k (by omega), w1.keys k (by omega)]

theorem and15 (x : Word) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem qNext_lt (m q e : Nat) : qNext m q e < 16 := Nat.mod_lt _ (by decide)

theorem mNext_lt {M q : Nat} (hM : M < 2 ^ 31) (hq : q < 16) : mNext M q < 2 ^ 31 := by
  unfold mNext
  apply Nat.or_lt_two_pow hM
  have : 2 ^ q ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  calc 32768 * 2 ^ q ≤ 32768 * 2 ^ 15 := Nat.mul_le_mul_left _ this
    _ < 2 ^ 31 := by decide

structure CellRegs (s : MachineState) (m e q M n ptr : Nat) : Prop where
  x5 : s.getReg .x5 = W e
  x28 : s.getReg .x28 = W q
  x6 : s.getReg .x6 = W M
  x7 : s.getReg .x7 = W n
  x10 : s.getReg .x10 = W ptr
  x13 : s.getReg .x13 = W m
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

theorem cell_loop {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m : Nat} (hm1 : 1 ≤ m) (hm : m < 16) :
    ∀ n e q M ptr (s : MachineState), 1 ≤ n → s.pc = pc + W 36 → CellRegs s m e q M n ptr →
      e < 2 ^ 16 → q < 16 → M < 2 ^ 31 → ptr % 4 = 0 → ptr + 4 * n ≤ MEMORY_BYTES →
      ∃ t, Steps im s (14 * n) (20 * n) t ∧ t.pc = pc + W 92 ∧ Wrote s t ptr (cellsFrom m n e q M) ∧
        t.getReg .x10 = W (ptr + 4 * n) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t := by
  have hmem := mem24
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro e q M ptr s _ hpc r he hq hM hp hz
    have hcA : CodeAt im (pc + W 36) cellACode := CodeAt.sub hc 9 10 (by decide)
    let u1 := cellABlock.res.st.toState s (cellABlock.res.pc.eval s + ((pc + W 36) - 0x1000#64))
    have hrA : Steps im s 10 16 u1 := symRun_reloc cellABlock (by decide) hcA s hpc trivial
    have hu1_pc : u1.pc = pc + W 76 := by
      simp only [u1, SymState.toState_pc, cellABlock.res, E.eval]
      exact bv_reloc_off pc _ _ _ rfl
    have hu1_pres : RegsPreserved [.x5, .x6, .x28, .x29] s u1 := SymState.regsPreserved rfl s _
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hm0 : W m ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have hqv : (rv64_remu (W q) (W m) + 1#64 + (W e &&& 15#64)) &&& 15#64 = W (qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : q % m < m := Nat.mod_lt _ (by omega)
      have h2 : e % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [and15, BitVec.toNat_add, BitVec.toNat_add, rv64_remu_toNat _ _ hm0, and15]
      simp only [bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by decide)),
        show (1#64 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : q % m + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q % m + 1 + e % 16 < 2 ^ 64)]
      rfl
    have hq' := qNext_lt m q e
    have hshl : (W 32768 <<< ((W (qNext m q e)).toNat % 64)) = W (32768 * 2 ^ qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 32768 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega : qNext m q e < 64), Nat.shiftLeft_eq]
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hMn := mNext_lt hM hq'
    have hor : W M ||| W (32768 * 2 ^ qNext m q e) = W (mNext M (qNext m q e)) := by
      apply BitVec.eq_of_toNat_eq
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_x28 : u1.getReg .x28 = W (qNext m q e) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5]
      exact hqv
    have hu1_x6 : u1.getReg .x6 = W (mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30]
      rw [hqv, hshl, hor]
    have hu1_x5 : u1.getReg .x5 = W (e / 16) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval, r.x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e / 16 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
      rfl
    have hu1_x29 : u1.getReg .x29 = W (qNext m q e * 72 + mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30, r.x31]
      rw [hqv, hshl, hor, ← BitVec.ofNat_mul, bv_ofNat_add]
    have hu1_x10 : u1.getReg .x10 = W ptr := (hu1_pres .x10 (by decide)).trans r.x10
    have hfS : fetch im u1 = some (.base (.SW .x10 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 19 0x01d52023#32 rfl u1 (by rw [hu1_pc])]; rfl
    let v := qNext m q e * 72 + mNext M (qNext m q e)
    have hrS := step_sw hfS (p := ptr) (v := v) (by rw [hu1_x10]; exact BitVec.add_zero _) hu1_x29 hp (by omega)
    let u2 := (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = pc + W 80 := by
      show u1.pc + 4 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
    have hw1 : Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] := by
      have h := Wrote.one u1 hp (by omega) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide))
      have e2 : BitVec.ofNat 32 (v % 2 ^ 32) = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [e2] at h
      have h' : Wrote s (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
        ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
          fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
      exact h'.congr (fun _ => MachineState.getMem_setPC)
    have hcB : CodeAt im (pc + W 80) cellBCode := CodeAt.sub hc 20 3 (by decide)
    let u3 := cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2 + ((pc + W 80) - 0x1000#64))
    have hrB : Steps im u2 3 3 u3 := symRun_reloc cellBBlock (by decide) hcB u2 hu2_pc trivial
    have hu3_pres : RegsPreserved [.x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun _ => rfl
    have hu3_x7 : u3.getReg .x7 = W n := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      exact bv_add_neg_one (by omega)
    have hu3_x10 : u3.getReg .x10 = W (ptr + 4) := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg, hu1_x10]
      exact bv_ofNat_add _ _
    have hu3_pc : u3.pc = if n = 0 then pc + W 92 else pc + W 36 := by
      simp only [u3, SymState.toState_pc, cellBBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      rw [bv_add_neg_one (show n + 1 < 2 ^ 64 by omega)]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      · rw [if_neg hn]
        have : (W n != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        simp only [this, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
    have hpres3 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s u3 := fun r hr =>
      (hu3_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h]))).trans
        ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> simp [h]))))
    have hw3 : Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
      hw1.congr hu3_mem
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, ?_, hu3_pc, ?_, hu3_x10, hpres3⟩
      · exact Steps.of_eq ((hrA.trans hrS).trans hrB) (by omega) (by omega)
      · simpa [cellsFrom] using hw3
    · rw [if_neg hn] at hu3_pc
      have r3 : CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr + 4) :=
        ⟨(hu3_pres .x5 (by decide)).trans hu1_x5, (hu3_pres .x28 (by decide)).trans hu1_x28,
         (hu3_pres .x6 (by decide)).trans hu1_x6, hu3_x7, hu3_x10,
         (hu3_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans r.x13),
         (hu3_pres .x30 (by decide)).trans ((hu1_pres .x30 (by decide)).trans r.x30),
         (hu3_pres .x31 (by decide)).trans ((hu1_pres .x31 (by decide)).trans r.x31)⟩
      obtain ⟨t, hrt, htpc, hwt, ht10, htpres⟩ :=
        ih (e / 16) _ _ (ptr + 4) u3 (by omega) hu3_pc r3 (by omega) hq' hMn (by omega) (by omega)
      refine ⟨t, Steps.of_eq (((hrA.trans hrS).trans hrB).trans hrt) (by omega) (by omega), htpc, ?_,
        by rw [ht10]; congr 1; omega, ?_⟩
      · have := hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length]; omega)
        simpa [cellsFrom] using this
      · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)

structure RowRegs (s : MachineState) (m w dp ptr k : Nat) : Prop where
  x2 : s.getReg .x2 = W dp
  x10 : s.getReg .x10 = W ptr
  x12 : s.getReg .x12 = W (w - 1)
  x13 : s.getReg .x13 = W m
  x14 : s.getReg .x14 = W k
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

theorem bne_W (n : Nat) (hn : n < 2 ^ 64) : (W n != 0#64) = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have : W n ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt hn] at this; simp at this; omega
    simp [this, h]

theorem not_mem_of {r : Reg} {xs ys : List Reg} (hr : r ∉ ys) (h : ∀ x ∈ xs, x ∈ ys) : r ∉ xs :=
  fun hx => hr (h r hx)

theorem row_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) {dp ptr k e : Nat} (s : MachineState) (hpc : s.pc = pc + W 4) (r : RowRegs s m w dp ptr k)
    (hk : 1 ≤ k) (hk9 : k ≤ 9) (hd2 : dp % 2 = 0) (hdz : dp + 2 ≤ MEMORY_BYTES)
    (he : (s.getHalfword (W dp)).toNat = e) (hp : ptr % 4 = 0) (hz : ptr + 4 * w ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (10 + 14 * (w - 1)) (10 + 20 * (w - 1)) t ∧
      t.pc = (if k = 1 then pc + W 100 else pc + W 4) ∧ Wrote s t ptr (rowCells m w e) ∧
      RowRegs t m w (dp + 2) (ptr + 4 * w) (k - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hfL : fetch im s = some (.base (.LHU .x5 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 1 0x00015283#32 rfl s (by rw [hpc])]; rfl
  have hrL := step_lhu hfL (a := dp) (by rw [r.x2]; exact BitVec.add_zero _) hd2 hdz
  let u1 := (s.setReg .x5 ((s.getHalfword (BitVec.ofNat 64 dp)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = pc + W 8 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hu1_x5 : u1.getReg .x5 = W e := by
    simp only [u1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, he, bv_ofNat_toNat_of_lt (by have := (s.getHalfword (W dp)).isLt; omega)]
    have := (s.getHalfword (W dp)).isLt
    omega
  have hu1_reg : ∀ x, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have hcS : CodeAt im (pc + W 8) spCode := CodeAt.sub hc 2 1 (by decide)
  let u2 := spBlock.res.st.toState u1 (spBlock.res.pc.eval u1 + ((pc + W 8) - 0x1000#64))
  have hrS : Steps im u1 1 1 u2 := symRun_reloc spBlock (by decide) hcS u1 hu1_pc trivial
  have hu2_pc : u2.pc = pc + W 12 := by
    simp only [u2, SymState.toState_pc, spBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_x2 : u2.getReg .x2 = W (dp + 2) := by
    simp only [u2, SymState.toState_getReg, spBlock.res, RegFile.get, E.eval, BinOp.eval,
      hu1_reg .x2 (by decide), r.x2]
    exact bv_ofNat_add _ _
  have hu2_x10 : u2.getReg .x10 = W ptr :=
    (hu2_pres .x10 (by decide)).trans ((hu1_reg .x10 (by decide)).trans r.x10)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 3 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := ptr) (v := 0) (by rw [hu2_x10]; exact BitVec.add_zero _) rfl hp (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 16 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote s u3 ptr [0] := by
    have h := Wrote.one u2 hp (by omega) (show 0 < 2 ^ 32 by decide)
    have hm2 : ∀ k, u2.getMem k = s.getMem k := fun k => (hu2_mem k).trans (hu1_mem k)
    have h' : Wrote s (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
      ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a), fun k hk => (h.keys k hk).trans (hm2 k)⟩
    exact h'.congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  have hcA : CodeAt im (pc + W 16) rowACode := CodeAt.sub hc 4 5 (by decide)
  let u4 := rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3 + ((pc + W 16) - 0x1000#64))
  have hrA : Steps im u3 5 5 u4 := symRun_reloc rowABlock (by decide) hcA u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 36 := by
    simp only [u4, SymState.toState_pc, rowABlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hs_u3 : ∀ x, x ≠ .x2 → x ≠ .x5 → u3.getReg x = s.getReg x := fun x h2 h5 =>
    (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
  have hu4_x10 : u4.getReg .x10 = W (ptr + 4) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, hu2_x10]
    exact bv_ofNat_add _ _
  have hu4_x7 : u4.getReg .x7 = W (w - 1) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
    rw [hs_u3 .x12 (by decide) (by decide), r.x12]
  have hu4_x6 : u4.getReg .x6 = W 13760 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_x28 : u4.getReg .x28 = W 0 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → u4.getReg x = s.getReg x :=
    fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6, h7, h10, h28])).trans (hs_u3 x h2 h5)
  have hu4_x5 : u4.getReg .x5 = W e :=
    (hu4_pres .x5 (by decide)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by decide)).trans hu1_x5))
  have hcr : CellRegs u4 m e 0 13760 (w - 1) (ptr + 4) :=
    ⟨hu4_x5, hu4_x28, hu4_x6, hu4_x7, hu4_x10,
     (hu4_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x13,
     (hu4_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x30,
     (hu4_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x31⟩
  have he16 : e < 2 ^ 16 := by rw [← he]; exact (s.getHalfword (W dp)).isLt
  obtain ⟨u5, hrC, hu5_pc, hw5, hu5_x10, hu5_pres⟩ :=
    cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr + 4) u4 (by omega) hu4_pc hcr he16 (by decide) (by decide)
      (by omega) (by omega)
  have hcT : CodeAt im (pc + W 92) tailCode := CodeAt.sub hc 23 2 (by decide)
  let u6 := tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5 + ((pc + W 92) - 0x1000#64))
  have hrT : Steps im u5 2 2 u6 := symRun_reloc tailBlock (by decide) hcT u5 hu5_pc trivial
  have hu6_pres : RegsPreserved [.x14] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → x ≠ .x29 →
      u5.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h28 h29 =>
    (hu5_pres x (by simp [h5, h6, h7, h10, h28, h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
  have hu5_x14 : u5.getReg .x14 = W k :=
    (hu5_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x14
  have hu6_x14 : u6.getReg .x14 = W (k - 1) := by
    simp only [u6, SymState.toState_getReg, tailBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_x14]
    rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]
    exact bv_add_neg_one (by omega)
  have hu6_pc : u6.pc = if k = 1 then pc + W 100 else pc + W 4 := by
    simp only [u6, SymState.toState_pc, tailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu5_x14]
    rw [show W k = W ((k - 1) + 1) by congr 1; omega, bv_add_neg_one (by omega), bne_W _ (by omega)]
    by_cases hk1 : k - 1 = 0
    · rw [if_pos (show k = 1 by omega), if_neg (show ¬ (decide (k - 1 ≠ 0) = true) by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg (show ¬ k = 1 by omega), if_pos (show decide (k - 1 ≠ 0) = true by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
  have hu6_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x14 → x ≠ .x28 → x ≠ .x29 →
      u6.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
    (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
  refine ⟨u6, Steps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by omega) (by omega),
    hu6_pc, ?_, ⟨?_, ?_, ?_, ?_, hu6_x14, ?_, ?_⟩, ?_⟩
  · have hw4 : Wrote s u4 ptr [0] := hw3.congr hu4_mem
    have h := hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length]; omega)
    have h' := h.congr hu6_mem
    simpa [rowCells] using h'
  · rw [hu6_pres .x2 (by decide), hu5_pres .x2 (by decide), hu4_pres .x2 (by decide), hu3_reg, hu2_x2]
  · rw [hu6_pres .x10 (by decide), hu5_x10]; congr 1; omega
  · exact (hu6_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x12
  · exact (hu6_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x13
  · exact (hu6_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x30
  · exact (hu6_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x31
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h2, h5, h6, h7, h10, h14, h28, h29⟩ := hx
    exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29

theorem rows_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) : ∀ (ds : List Nat) (s : MachineState) (dp ptr : Nat),
      1 ≤ ds.length → ds.length ≤ 9 → s.pc = pc + W 4 → RowRegs s m w dp ptr ds.length →
      dp % 2 = 0 → dp + 2 * ds.length ≤ MEMORY_BYTES →
      (∀ i < ds.length, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) →
      ptr % 4 = 0 → ptr + 4 * w * ds.length ≤ MEMORY_BYTES → ptr + 4 * w * (ds.length - 1) ≤ dp - dp % 4 →
      ∃ t, Steps im s (ds.length * (10 + 14 * (w - 1))) (ds.length * (10 + 20 * (w - 1))) t ∧
        t.pc = pc + W 100 ∧ Wrote s t ptr (ds.flatMap (rowCells m w)) ∧
        RowRegs t m w (dp + 2 * ds.length) (ptr + 4 * w * ds.length) 0 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp at h
  | cons e rest ih =>
    intro s dp ptr _ hlen hpc r hd2 hdz hdesc hp hz hsep
    simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
    obtain ⟨u, hru, hupc, hwu, ru, hupres⟩ :=
      row_run hc hm1 hm hw s hpc r (by omega) hlen hd2 (by omega)
        (by simpa using hdesc 0 (by omega)) hp (by nlinarith)
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_nil, Nat.zero_add, if_pos] at hupc ru ⊢
      refine ⟨u, Steps.of_eq hru (by omega) (by omega), by simpa using hupc, by simpa using hwu,
        by simpa using ru, hupres⟩
    · have hl : 1 ≤ rest.length := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons _ _ => simp
      rw [if_neg (by omega)] at hupc
      have hdesc' : ∀ i < rest.length, (u.getHalfword (W (dp + 2 + 2 * i))).toNat = rest.getD i 0 := by
        intro i hi
        have h := hdesc (i + 1) (by omega)
        rw [show dp + 2 * (i + 1) = dp + 2 + 2 * i by omega, List.getD_cons_succ] at h
        rw [← h, half_w32 u (by omega) (by omega), half_w32 s (by omega) (by omega)]
        have hw4 : 4 * w ≤ 4 * w * rest.length := Nat.le_mul_of_pos_right _ (by omega)
        have hl1 : 4 * w * (rest.length + 1 - 1) = 4 * w * rest.length := by rw [Nat.add_sub_cancel]
        rw [hwu.out _ (by omega) (by omega) (Or.inr (by
          rw [rowCells_length m w e (by omega)]
          have : dp - dp % 4 ≤ dp + 2 + 2 * i - (dp + 2 + 2 * i) % 4 := by omega
          omega))]
      have ru' : RowRegs u m w (dp + 2) (ptr + 4 * w) rest.length := by
        simpa using ru
      have hsep' : ptr + 4 * w + 4 * w * (rest.length - 1) ≤ dp + 2 - (dp + 2) % 4 := by
        have e1 : 4 * w * (rest.length + 1 - 1) = 4 * w + 4 * w * (rest.length - 1) := by
          rw [show rest.length + 1 - 1 = (rest.length - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; ring
        have : dp - dp % 4 ≤ dp + 2 - (dp + 2) % 4 := by omega
        omega
      obtain ⟨t, hrt, htpc, hwt, rt, htpres⟩ :=
        ih u (dp + 2) (ptr + 4 * w) hl (by omega) hupc ru' (by omega) (by omega) hdesc' (by omega)
          (by nlinarith) hsep'
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by ring) (by ring), htpc, ?_, ?_, ?_⟩
      · have h := hwu.append (by rw [rowCells_length m w e (by omega)]; exact hwt) hp
          (by rw [rowCells_length m w e (by omega), List.length_flatMap]
              simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul]
              nlinarith)
        simpa using h
      · have e1 : dp + 2 + 2 * rest.length = dp + 2 * (rest.length + 1) := by ring
        have e2 : ptr + 4 * w + 4 * w * rest.length = ptr + 4 * w * (rest.length + 1) := by ring
        rw [← e1, ← e2]; exact rt
      · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)

def tabSteps (w : Nat) : Nat := 1 + 9 * (10 + 14 * (w - 1)) + 3
def tabCycles (w : Nat) : Nat := 1 + 9 * (10 + 20 * (w - 1)) + 3

theorem tab_run {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) {m w base dp : Nat} {ds : List Nat}
    (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) (hds : ds.length = 9)
    (hb : base % 4 = 0) (hz : base + 4 * (9 * w + 1) ≤ MEMORY_BYTES) (hdp : dp % 2 = 0)
    (hdz : dp + 18 ≤ MEMORY_BYTES) (hsep : base + 32 * w ≤ dp - dp % 4)
    (s : MachineState) (hpc : s.pc = pc)
    (hx2 : s.getReg .x2 = W dp) (hx10 : s.getReg .x10 = W base) (hx12 : s.getReg .x12 = W (w - 1))
    (hx13 : s.getReg .x13 = W m) (hx30 : s.getReg .x30 = W 32768) (hx31 : s.getReg .x31 = W 72)
    (hdesc : ∀ i < 9, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) :
    ∃ t, Steps im s (tabSteps w) (tabCycles w) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Wrote s t base (tabCells m w ds) ∧ t.getReg .x10 = W (base + 4 * (9 * w + 1)) ∧
      t.getReg .x2 = W (dp + 18) ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hcP : CodeAt im (pc + W 0) proCode := CodeAt.sub hc 0 1 (by decide)
  let u1 := proBlock.res.st.toState s (proBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have hrP : Steps im s 1 1 u1 := symRun_reloc proBlock (by decide) hcP s (by rw [hpc]; exact (BitVec.add_zero pc).symm) trivial
  have hu1_pc : u1.pc = pc + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x14 : u1.getReg .x14 = W 9 := by
    simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]
  have r1 : RowRegs u1 m w dp base ds.length := by
    rw [hds]
    exact ⟨(hu1_pres .x2 (by decide)).trans hx2, (hu1_pres .x10 (by decide)).trans hx10,
      (hu1_pres .x12 (by decide)).trans hx12, (hu1_pres .x13 (by decide)).trans hx13, hu1_x14,
      (hu1_pres .x30 (by decide)).trans hx30, (hu1_pres .x31 (by decide)).trans hx31⟩
  have hdesc1 : ∀ i < ds.length, (u1.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0 := by
    intro i hi
    rw [hds] at hi
    unfold MachineState.getHalfword
    rw [hu1_mem]
    exact hdesc i hi
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, hu2_pres⟩ :=
    rows_run (tabBody_of hc) hm1 hm hw ds u1 dp base (by omega) (by omega) hu1_pc r1 (by omega) (by omega) hdesc1 hb
      (by rw [hds]; nlinarith) (by rw [hds]; omega)
  rw [hds] at r2
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 25 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := base + 4 * w * 9) (v := 0) (by rw [r2.x10]; exact BitVec.add_zero _) rfl
    (by omega) (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 (base + 4 * w * 9)) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 104 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote u2 u3 (base + 4 * w * 9) [0] :=
    (Wrote.one u2 (by omega) (by omega) (show 0 < 2 ^ 32 by decide)).congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  have hcF : CodeAt im (pc + W 104) finCode := CodeAt.sub hc 26 1 (by decide)
  let u4 := finBlock.res.st.toState u3 (finBlock.res.pc.eval u3 + ((pc + W 104) - 0x1000#64))
  have hrF : Steps im u3 1 1 u4 := symRun_reloc finBlock (by decide) hcF u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 108 := by
    simp only [u4, SymState.toState_pc, finBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu4_x10 : u4.getReg .x10 = W (base + 4 * (9 * w + 1)) := by
    simp only [u4, SymState.toState_getReg, finBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, r2.x10]
    rw [bv_ofNat_add]; congr 1; ring
  have hfJ : fetch im u4 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 27 0x00008067#32 rfl u4 (by rw [hu4_pc])]; rfl
  have hrJ := BootNtt.Steps.of_jalr_reg hfJ
  have hu4_x1 : u4.getReg .x1 = s.getReg .x1 :=
    (hu4_pres .x1 (by decide)).trans ((hu3_reg .x1).trans ((hu2_pres .x1 (by decide)).trans
      (hu1_pres .x1 (by decide))))
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64), Steps.of_eq (((((hrP.trans hrR).trans hrZ).trans hrF).trans hrJ))
    (by unfold tabSteps; rw [hds] <;> ring) (by unfold tabCycles; rw [hds] <;> ring), by rw [hu4_x1]; rfl, ?_, ?_, ?_, ?_⟩
  · have hw12 : Wrote s u2 base (ds.flatMap (rowCells m w)) := by
      have h := hw2
      exact ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
        fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
    have hlen : (ds.flatMap (rowCells m w)).length = 9 * w := by
      rw [List.length_flatMap]
      simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul, hds]
    have h := hw12.append (by rw [hlen, show base + 4 * (9 * w) = base + 4 * w * 9 by ring]; exact hw3) hb
      (by rw [hlen]; simp; omega)
    have h' : Wrote s (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) base (ds.flatMap (rowCells m w) ++ [0]) :=
      (h.congr hu4_mem).congr (fun _ => MachineState.getMem_setPC)
    simpa [tabCells] using h'
  · rw [MachineState.getReg_setPC, hu4_x10]
  · rw [MachineState.getReg_setPC, hu4_pres .x2 (by decide), hu3_reg, r2.x2]
  · intro x hx
    rw [MachineState.getReg_setPC, hu4_pres x (not_mem_of hx (by simp)), hu3_reg,
      hu2_pres x hx, hu1_pres x (not_mem_of hx (by simp))]

/-! Verifier specialization. The second mask alone determines the low
nibble, including when the descriptor still has higher nibbles. -/
namespace Late
structure RowRegs (s : MachineState) (m w dp ptr k : Nat) : Prop where
  x2 : s.getReg .x2 + 414#64 = W dp
  x10 : s.getReg .x10 = W ptr
  x12 : s.getReg .x12 = W (w - 1)
  x13 : s.getReg .x13 = W m
  x14 : s.getReg .x14 = W k
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

def tabBody : List (BitVec 32) := VTape.tabWords.take 24
abbrev cellACode := (tabBody.drop 9).take 9
abbrev cellBCode := (tabBody.drop 19).take 3
abbrev tailCode := (tabBody.drop 22).take 2
shrincs_block cellABlock := symRun {} cellACode 0x1000#64 9
shrincs_block cellBBlock := symRun {} cellBCode 0x1000#64 3
shrincs_block tailBlock := symRun {} tailCode 0x1000#64 2

theorem cell_loop {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m : Nat} (hm1 : 1 ≤ m) (hm : m < 16) :
    ∀ n e q M ptr (s : MachineState), 1 ≤ n → s.pc = pc + W 36 → CellRegs s m e q M n ptr →
      e < 2 ^ 16 → q < 16 → M < 2 ^ 31 → ptr % 4 = 0 → ptr + 4 * n ≤ MEMORY_BYTES →
      ∃ t, Steps im s (13 * n) (19 * n) t ∧ t.pc = pc + W 88 ∧ Wrote s t ptr (cellsFrom m n e q M) ∧
        t.getReg .x10 = W (ptr + 4 * n) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t := by
  have hmem := mem24
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro e q M ptr s _ hpc r he hq hM hp hz
    have hcA : CodeAt im (pc + W 36) cellACode := CodeAt.sub hc 9 9 (by decide)
    let u1 := cellABlock.res.st.toState s (cellABlock.res.pc.eval s + ((pc + W 36) - 0x1000#64))
    have hrA : Steps im s 9 15 u1 := symRun_reloc cellABlock (by decide) hcA s hpc trivial
    have hu1_pc : u1.pc = pc + W 72 := by
      simp only [u1, SymState.toState_pc, cellABlock.res, E.eval]
      exact bv_reloc_off pc _ _ _ rfl
    have hu1_pres : RegsPreserved [.x5, .x6, .x28, .x29] s u1 := SymState.regsPreserved rfl s _
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hm0 : W m ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have hqv : (rv64_remu (W q) (W m) + 1#64 + W e) &&& 15#64 = W (qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : q % m < m := Nat.mod_lt _ (by omega)
      have h2 : e % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [and15, BitVec.toNat_add, BitVec.toNat_add, rv64_remu_toNat _ _ hm0]
      simp only [bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by decide)),
        show (1#64 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : q % m + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q % m + 1 + e < 2 ^ 64)]
      unfold qNext
      omega
    have hq' := qNext_lt m q e
    have hshl : (W 32768 <<< ((W (qNext m q e)).toNat % 64)) = W (32768 * 2 ^ qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 32768 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega : qNext m q e < 64), Nat.shiftLeft_eq]
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hMn := mNext_lt hM hq'
    have hor : W M ||| W (32768 * 2 ^ qNext m q e) = W (mNext M (qNext m q e)) := by
      apply BitVec.eq_of_toNat_eq
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_x28 : u1.getReg .x28 = W (qNext m q e) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5]
      exact hqv
    have hu1_x6 : u1.getReg .x6 = W (mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30]
      rw [hqv, hshl, hor]
    have hu1_x5 : u1.getReg .x5 = W (e / 16) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval, r.x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e / 16 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
      rfl
    have hu1_x29 : u1.getReg .x29 = W (qNext m q e * 72 + mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30, r.x31]
      rw [hqv, hshl, hor, ← BitVec.ofNat_mul, bv_ofNat_add]
    have hu1_x10 : u1.getReg .x10 = W ptr := (hu1_pres .x10 (by decide)).trans r.x10
    have hfS : fetch im u1 = some (.base (.SW .x10 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 18 0x01d52023#32 rfl u1 (by rw [hu1_pc])]; rfl
    let v := qNext m q e * 72 + mNext M (qNext m q e)
    have hrS := step_sw hfS (p := ptr) (v := v) (by rw [hu1_x10]; exact BitVec.add_zero _) hu1_x29 hp (by omega)
    let u2 := (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = pc + W 76 := by
      show u1.pc + 4 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
    have hw1 : Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] := by
      have h := Wrote.one u1 hp (by omega) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide))
      have e2 : BitVec.ofNat 32 (v % 2 ^ 32) = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [e2] at h
      have h' : Wrote s (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
        ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
          fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
      exact h'.congr (fun _ => MachineState.getMem_setPC)
    have hcB : CodeAt im (pc + W 76) cellBCode := CodeAt.sub hc 19 3 (by decide)
    let u3 := cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2 + ((pc + W 76) - 0x1000#64))
    have hrB : Steps im u2 3 3 u3 := symRun_reloc cellBBlock (by decide) hcB u2 hu2_pc trivial
    have hu3_pres : RegsPreserved [.x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun _ => rfl
    have hu3_x7 : u3.getReg .x7 = W n := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      exact bv_add_neg_one (by omega)
    have hu3_x10 : u3.getReg .x10 = W (ptr + 4) := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg, hu1_x10]
      exact bv_ofNat_add _ _
    have hu3_pc : u3.pc = if n = 0 then pc + W 88 else pc + W 36 := by
      simp only [u3, SymState.toState_pc, cellBBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      rw [bv_add_neg_one (show n + 1 < 2 ^ 64 by omega)]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      · rw [if_neg hn]
        have : (W n != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        simp only [this, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
    have hpres3 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s u3 := fun r hr =>
      (hu3_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h]))).trans
        ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> simp [h]))))
    have hw3 : Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
      hw1.congr hu3_mem
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, ?_, hu3_pc, ?_, hu3_x10, hpres3⟩
      · exact Steps.of_eq ((hrA.trans hrS).trans hrB) (by omega) (by omega)
      · simpa [cellsFrom] using hw3
    · rw [if_neg hn] at hu3_pc
      have r3 : CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr + 4) :=
        ⟨(hu3_pres .x5 (by decide)).trans hu1_x5, (hu3_pres .x28 (by decide)).trans hu1_x28,
         (hu3_pres .x6 (by decide)).trans hu1_x6, hu3_x7, hu3_x10,
         (hu3_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans r.x13),
         (hu3_pres .x30 (by decide)).trans ((hu1_pres .x30 (by decide)).trans r.x30),
         (hu3_pres .x31 (by decide)).trans ((hu1_pres .x31 (by decide)).trans r.x31)⟩
      obtain ⟨t, hrt, htpc, hwt, ht10, htpres⟩ :=
        ih (e / 16) _ _ (ptr + 4) u3 (by omega) hu3_pc r3 (by omega) hq' hMn (by omega) (by omega)
      refine ⟨t, Steps.of_eq (((hrA.trans hrS).trans hrB).trans hrt) (by omega) (by omega), htpc, ?_,
        by rw [ht10]; congr 1; omega, ?_⟩
      · have := hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length]; omega)
        simpa [cellsFrom] using this
      · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)

theorem row_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) {dp ptr k e : Nat} (s : MachineState) (hpc : s.pc = pc + W 4) (r : RowRegs s m w dp ptr k)
    (hk : 1 ≤ k) (hk9 : k ≤ 9) (hd2 : dp % 2 = 0) (hdz : dp + 2 ≤ MEMORY_BYTES)
    (he : (s.getHalfword (W dp)).toNat = e) (hp : ptr % 4 = 0) (hz : ptr + 4 * w ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (10 + 13 * (w - 1)) (10 + 19 * (w - 1)) t ∧
      t.pc = (if k = 1 then pc + W 96 else pc + W 4) ∧ Wrote s t ptr (rowCells m w e) ∧
      RowRegs t m w (dp + 2) (ptr + 4 * w) (k - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hfL : fetch im s = some (.base (.LHU .x5 .x2 414#12)) := by
    rw [CodeAt.fetch_at hc 1 0x19e15283#32 rfl s (by rw [hpc])]; rfl
  have hrL := step_lhu hfL (a := dp) r.x2 hd2 hdz
  let u1 := (s.setReg .x5 ((s.getHalfword (BitVec.ofNat 64 dp)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = pc + W 8 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hu1_x5 : u1.getReg .x5 = W e := by
    simp only [u1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, he, bv_ofNat_toNat_of_lt (by have := (s.getHalfword (W dp)).isLt; omega)]
    have := (s.getHalfword (W dp)).isLt
    omega
  have hu1_reg : ∀ x, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have hcS : CodeAt im (pc + W 8) spCode := CodeAt.sub hc 2 1 (by decide)
  let u2 := spBlock.res.st.toState u1 (spBlock.res.pc.eval u1 + ((pc + W 8) - 0x1000#64))
  have hrS : Steps im u1 1 1 u2 := symRun_reloc spBlock (by decide) hcS u1 hu1_pc trivial
  have hu2_pc : u2.pc = pc + W 12 := by
    simp only [u2, SymState.toState_pc, spBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_x2 : u2.getReg .x2 + 414#64 = W (dp + 2) := by
    simp only [u2, SymState.toState_getReg, spBlock.res, RegFile.get, E.eval, BinOp.eval,
      hu1_reg .x2 (by decide)]
    rw [BitVec.add_assoc, BitVec.add_comm _ 414#64, ← BitVec.add_assoc, r.x2]
    exact bv_ofNat_add _ _
  have hu2_x10 : u2.getReg .x10 = W ptr :=
    (hu2_pres .x10 (by decide)).trans ((hu1_reg .x10 (by decide)).trans r.x10)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 3 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := ptr) (v := 0) (by rw [hu2_x10]; exact BitVec.add_zero _) rfl hp (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 16 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote s u3 ptr [0] := by
    have h := Wrote.one u2 hp (by omega) (show 0 < 2 ^ 32 by decide)
    have hm2 : ∀ k, u2.getMem k = s.getMem k := fun k => (hu2_mem k).trans (hu1_mem k)
    have h' : Wrote s (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
      ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a), fun k hk => (h.keys k hk).trans (hm2 k)⟩
    exact h'.congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  have hcA : CodeAt im (pc + W 16) rowACode := CodeAt.sub hc 4 5 (by decide)
  let u4 := rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3 + ((pc + W 16) - 0x1000#64))
  have hrA : Steps im u3 5 5 u4 := symRun_reloc rowABlock (by decide) hcA u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 36 := by
    simp only [u4, SymState.toState_pc, rowABlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hs_u3 : ∀ x, x ≠ .x2 → x ≠ .x5 → u3.getReg x = s.getReg x := fun x h2 h5 =>
    (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
  have hu4_x10 : u4.getReg .x10 = W (ptr + 4) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, hu2_x10]
    exact bv_ofNat_add _ _
  have hu4_x7 : u4.getReg .x7 = W (w - 1) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
    rw [hs_u3 .x12 (by decide) (by decide), r.x12]
  have hu4_x6 : u4.getReg .x6 = W 13760 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_x28 : u4.getReg .x28 = W 0 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → u4.getReg x = s.getReg x :=
    fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6, h7, h10, h28])).trans (hs_u3 x h2 h5)
  have hu4_x5 : u4.getReg .x5 = W e :=
    (hu4_pres .x5 (by decide)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by decide)).trans hu1_x5))
  have hcr : CellRegs u4 m e 0 13760 (w - 1) (ptr + 4) :=
    ⟨hu4_x5, hu4_x28, hu4_x6, hu4_x7, hu4_x10,
     (hu4_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x13,
     (hu4_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x30,
     (hu4_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x31⟩
  have he16 : e < 2 ^ 16 := by rw [← he]; exact (s.getHalfword (W dp)).isLt
  obtain ⟨u5, hrC, hu5_pc, hw5, hu5_x10, hu5_pres⟩ :=
    cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr + 4) u4 (by omega) hu4_pc hcr he16 (by decide) (by decide)
      (by omega) (by omega)
  have hcT : CodeAt im (pc + W 88) tailCode := CodeAt.sub hc 22 2 (by decide)
  let u6 := tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5 + ((pc + W 88) - 0x1000#64))
  have hrT : Steps im u5 2 2 u6 := symRun_reloc tailBlock (by decide) hcT u5 hu5_pc trivial
  have hu6_pres : RegsPreserved [.x14] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → x ≠ .x29 →
      u5.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h28 h29 =>
    (hu5_pres x (by simp [h5, h6, h7, h10, h28, h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
  have hu5_x14 : u5.getReg .x14 = W k :=
    (hu5_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x14
  have hu6_x14 : u6.getReg .x14 = W (k - 1) := by
    simp only [u6, SymState.toState_getReg, tailBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_x14]
    rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]
    exact bv_add_neg_one (by omega)
  have hu6_pc : u6.pc = if k = 1 then pc + W 96 else pc + W 4 := by
    simp only [u6, SymState.toState_pc, tailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu5_x14]
    rw [show W k = W ((k - 1) + 1) by congr 1; omega, bv_add_neg_one (by omega), bne_W _ (by omega)]
    by_cases hk1 : k - 1 = 0
    · rw [if_pos (show k = 1 by omega), if_neg (show ¬ (decide (k - 1 ≠ 0) = true) by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg (show ¬ k = 1 by omega), if_pos (show decide (k - 1 ≠ 0) = true by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
  have hu6_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x14 → x ≠ .x28 → x ≠ .x29 →
      u6.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
    (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
  refine ⟨u6, Steps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by omega) (by omega),
    hu6_pc, ?_, ⟨?_, ?_, ?_, ?_, hu6_x14, ?_, ?_⟩, ?_⟩
  · have hw4 : Wrote s u4 ptr [0] := hw3.congr hu4_mem
    have h := hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length]; omega)
    have h' := h.congr hu6_mem
    simpa [rowCells] using h'
  · rw [hu6_pres .x2 (by decide), hu5_pres .x2 (by decide), hu4_pres .x2 (by decide), hu3_reg, hu2_x2]
  · rw [hu6_pres .x10 (by decide), hu5_x10]; congr 1; omega
  · exact (hu6_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x12
  · exact (hu6_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x13
  · exact (hu6_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x30
  · exact (hu6_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x31
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h2, h5, h6, h7, h10, h14, h28, h29⟩ := hx
    exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29

theorem rows_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) : ∀ (ds : List Nat) (s : MachineState) (dp ptr : Nat),
      1 ≤ ds.length → ds.length ≤ 9 → s.pc = pc + W 4 → RowRegs s m w dp ptr ds.length →
      dp % 2 = 0 → dp + 2 * ds.length ≤ MEMORY_BYTES →
      (∀ i < ds.length, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) →
      ptr % 4 = 0 → ptr + 4 * w * ds.length ≤ MEMORY_BYTES → ptr + 4 * w * (ds.length - 1) ≤ dp - dp % 4 →
      ∃ t, Steps im s (ds.length * (10 + 13 * (w - 1))) (ds.length * (10 + 19 * (w - 1))) t ∧
        t.pc = pc + W 96 ∧ Wrote s t ptr (ds.flatMap (rowCells m w)) ∧
        RowRegs t m w (dp + 2 * ds.length) (ptr + 4 * w * ds.length) 0 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp at h
  | cons e rest ih =>
    intro s dp ptr _ hlen hpc r hd2 hdz hdesc hp hz hsep
    simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
    obtain ⟨u, hru, hupc, hwu, ru, hupres⟩ :=
      row_run hc hm1 hm hw s hpc r (by omega) hlen hd2 (by omega)
        (by simpa using hdesc 0 (by omega)) hp (by nlinarith)
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_nil, Nat.zero_add, if_pos] at hupc ru ⊢
      refine ⟨u, Steps.of_eq hru (by omega) (by omega), by simpa using hupc, by simpa using hwu,
        by simpa using ru, hupres⟩
    · have hl : 1 ≤ rest.length := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons _ _ => simp
      rw [if_neg (by omega)] at hupc
      have hdesc' : ∀ i < rest.length, (u.getHalfword (W (dp + 2 + 2 * i))).toNat = rest.getD i 0 := by
        intro i hi
        have h := hdesc (i + 1) (by omega)
        rw [show dp + 2 * (i + 1) = dp + 2 + 2 * i by omega, List.getD_cons_succ] at h
        rw [← h, half_w32 u (by omega) (by omega), half_w32 s (by omega) (by omega)]
        have hw4 : 4 * w ≤ 4 * w * rest.length := Nat.le_mul_of_pos_right _ (by omega)
        have hl1 : 4 * w * (rest.length + 1 - 1) = 4 * w * rest.length := by rw [Nat.add_sub_cancel]
        rw [hwu.out _ (by omega) (by omega) (Or.inr (by
          rw [rowCells_length m w e (by omega)]
          have : dp - dp % 4 ≤ dp + 2 + 2 * i - (dp + 2 + 2 * i) % 4 := by omega
          omega))]
      have ru' : RowRegs u m w (dp + 2) (ptr + 4 * w) rest.length := by
        simpa using ru
      have hsep' : ptr + 4 * w + 4 * w * (rest.length - 1) ≤ dp + 2 - (dp + 2) % 4 := by
        have e1 : 4 * w * (rest.length + 1 - 1) = 4 * w + 4 * w * (rest.length - 1) := by
          rw [show rest.length + 1 - 1 = (rest.length - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; ring
        have : dp - dp % 4 ≤ dp + 2 - (dp + 2) % 4 := by omega
        omega
      obtain ⟨t, hrt, htpc, hwt, rt, htpres⟩ :=
        ih u (dp + 2) (ptr + 4 * w) hl (by omega) hupc ru' (by omega) (by omega) hdesc' (by omega)
          (by nlinarith) hsep'
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by ring) (by ring), htpc, ?_, ?_, ?_⟩
      · have h := hwu.append (by rw [rowCells_length m w e (by omega)]; exact hwt) hp
          (by rw [rowCells_length m w e (by omega), List.length_flatMap]
              simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul]
              nlinarith)
        simpa using h
      · have e1 : dp + 2 + 2 * rest.length = dp + 2 * (rest.length + 1) := by ring
        have e2 : ptr + 4 * w + 4 * w * rest.length = ptr + 4 * w * (rest.length + 1) := by ring
        rw [← e1, ← e2]; exact rt
      · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)

end Late

/-- Yukon EV (idea: ty-perbole, submission e4c66d28): the verifier's copy of the generator ends at the row loop; the
final zero store and pointer step go (the caller steps `x10` past the pad cell, which keeps its initial zero). -/
def tabCodeV : List (BitVec 32) := VTape.tabWords

theorem tabCodeV_length : tabCodeV.length = 25 := rfl

theorem tabCodeV_body {im : Image} {pc : Word} (hc : CodeAt im pc tabCodeV) : CodeAt im pc Late.tabBody := by
  have h := CodeAt.sub hc 0 24 (by decide)
  rwa [show (tabCodeV.drop 0).take 24 = Late.tabBody by decide,
    show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h

theorem rows_length (m w : Nat) (ds : List Nat) (hw : 1 ≤ w) :
    (ds.flatMap (rowCells m w)).length = ds.length * w := by
  rw [List.length_flatMap]
  simp only [rowCells_length m w _ hw, List.map_const', List.sum_replicate, smul_eq_mul]

def tabStepsV (w : Nat) : Nat := 1 + 9 * (10 + 13 * (w - 1)) + 1
def tabCyclesV (w : Nat) : Nat := 1 + 9 * (10 + 19 * (w - 1)) + 1

theorem tab_runV {im : Image} {pc : Word} (hc : CodeAt im pc tabCodeV) {m w base dp : Nat} {ds : List Nat}
    (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) (hds : ds.length = 9)
    (hb : base % 4 = 0) (hz : base + 4 * (9 * w) ≤ MEMORY_BYTES) (hdp : dp % 2 = 0)
    (hdz : dp + 18 ≤ MEMORY_BYTES) (hsep : base + 32 * w ≤ dp - dp % 4)
    (s : MachineState) (hpc : s.pc = pc)
    (hx2 : s.getReg .x2 + 414#64 = W dp) (hx10 : s.getReg .x10 = W base) (hx12 : s.getReg .x12 = W (w - 1))
    (hx13 : s.getReg .x13 = W m) (hx30 : s.getReg .x30 = W 32768) (hx31 : s.getReg .x31 = W 72)
    (hdesc : ∀ i < 9, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) :
    ∃ t, Steps im s (tabStepsV w) (tabCyclesV w) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Wrote s t base (ds.flatMap (rowCells m w)) ∧ t.getReg .x10 = W (base + 4 * (9 * w)) ∧
      t.getReg .x2 + 414#64 = W (dp + 18) ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hcB := tabCodeV_body hc
  have hcP : CodeAt im (pc + W 0) proCode := CodeAt.sub hcB 0 1 (by decide)
  let u1 := proBlock.res.st.toState s (proBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have hrP : Steps im s 1 1 u1 := symRun_reloc proBlock (by decide) hcP s (by rw [hpc]; exact (BitVec.add_zero pc).symm) trivial
  have hu1_pc : u1.pc = pc + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x14 : u1.getReg .x14 = W 9 := by
    simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]
  have r1 : Late.RowRegs u1 m w dp base ds.length := by
    rw [hds]
    exact ⟨by rw [hu1_pres .x2 (by decide),hx2], (hu1_pres .x10 (by decide)).trans hx10,
      (hu1_pres .x12 (by decide)).trans hx12, (hu1_pres .x13 (by decide)).trans hx13, hu1_x14,
      (hu1_pres .x30 (by decide)).trans hx30, (hu1_pres .x31 (by decide)).trans hx31⟩
  have hdesc1 : ∀ i < ds.length, (u1.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0 := by
    intro i hi
    rw [hds] at hi
    unfold MachineState.getHalfword
    rw [hu1_mem]
    exact hdesc i hi
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, hu2_pres⟩ :=
    Late.rows_run hcB hm1 hm hw ds u1 dp base (by omega) (by omega) hu1_pc r1 (by omega) (by omega) hdesc1 hb
      (by rw [hds]; nlinarith) (by rw [hds]; omega)
  rw [hds] at r2
  have hfJ : fetch im u2 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 24 0x00008067#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrJ := BootNtt.Steps.of_jalr_reg hfJ
  have hu2_x1 : u2.getReg .x1 = s.getReg .x1 :=
    (hu2_pres .x1 (by decide)).trans (hu1_pres .x1 (by decide))
  refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64), Steps.of_eq ((hrP.trans hrR).trans hrJ)
    (by unfold tabStepsV; rw [hds] <;> ring) (by unfold tabCyclesV; rw [hds] <;> ring), by rw [hu2_x1]; rfl, ?_, ?_, ?_, ?_⟩
  · have hw12 : Wrote s u2 base (ds.flatMap (rowCells m w)) :=
      ⟨hw2.cells, fun a ha hz ho => (hw2.out a ha hz ho).trans (w32_congr hu1_mem a),
        fun k hk => (hw2.keys k hk).trans (hu1_mem k)⟩
    exact hw12.congr (fun _ => MachineState.getMem_setPC)
  · rw [MachineState.getReg_setPC, r2.x10, show base + 4 * w * 9 = base + 4 * (9 * w) by ring]
  · rw [MachineState.getReg_setPC, r2.x2]
  · intro x hx
    rw [MachineState.getReg_setPC, hu2_pres x hx, hu1_pres x (not_mem_of hx (by simp))]

-- (pruned tab_body_run) Yukon X8: the generator's body without the return (inlined in the keygen glue; keygen fall-through: iwantaname21, submission 733dc9e1).

def pairWords : List Nat → List Nat
  | a :: b :: r => (a + 2 ^ 32 * b) :: pairWords r
  | _ => []

theorem pairWords_length : ∀ cs : List Nat, (pairWords cs).length = cs.length / 2
  | [] => rfl
  | [_] => by simp [pairWords]
  | a :: b :: r => by
    rw [pairWords, List.length_cons, pairWords_length r]; simp only [List.length_cons]; omega

theorem pairWords_getD : ∀ (cs : List Nat) (i : Nat), 2 * i + 1 < cs.length →
    (pairWords cs).getD i 0 = cs.getD (2 * i) 0 + 2 ^ 32 * cs.getD (2 * i + 1) 0
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: r, 0, _ => by simp [pairWords]
  | a :: b :: r, i + 1, h => by
    simp only [List.length_cons] at h
    rw [pairWords, List.getD_cons_succ, pairWords_getD r i (by omega),
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl, List.getD_cons_succ, List.getD_cons_succ]

theorem wordsLE_drop_take : ∀ (ws : List Nat) (i : Nat), i < ws.length →
    ((wordsLE ws).drop (8 * i)).take 8 = bytesLE (ws.getD i 0) 8
  | [], _, h => by simp at h
  | w :: ws, 0, _ => by
    simp [wordsLE, bytesLE]
  | w :: ws, i + 1, h => by
    simp only [List.length_cons] at h
    have hl : (bytesLE w 8).length = 8 := by simp [bytesLE]
    have e : wordsLE (w :: ws) = bytesLE w 8 ++ wordsLE ws := by simp [wordsLE]
    rw [e, show 8 * (i + 1) = (bytesLE w 8).length + 8 * i by rw [hl]; ring, List.drop_append_length_add,
      List.getD_cons_succ]
    exact wordsLE_drop_take ws i (by omega)
where
  List.drop_append_length_add {α : Type} (l₁ l₂ : List α) (k : Nat) :
      (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
    rw [← List.drop_drop, List.drop_left]

theorem wordsLE_length' (ws : List Nat) : (wordsLE ws).length = 8 * ws.length := by
  rw [Survive.wordsLE_length]; ring

theorem dataAt_of_cells {t : MachineState} {base : Nat} {cs : List Nat}
    (hcells : ∀ g < cs.length, w32 t (base + 4 * g) = cs.getD g 0)
    (hb : base % 8 = 0) (hz : base + 4 * cs.length ≤ MEMORY_BYTES) :
    DataAt (wordsLE (pairWords cs)) base t := by
  have hmem := mem24
  intro i hi
  rw [wordsLE_length', pairWords_length] at hi
  rw [wordsLE_drop_take _ _ (by rw [pairWords_length]; omega), WDp.read_word,
    pairWords_getD _ _ (by omega), dword_w32 t (by omega) (by omega),
    show base + 8 * i + 4 = base + 4 * (2 * i + 1) by ring, show base + 8 * i = base + 4 * (2 * i) by ring,
    hcells _ (by omega), hcells _ (by omega)]

def descOdd : List Nat := [0x0, 0x2, 0x4, 0x5, 0xf77, 0x258, 0xe749, 0x2559, 0x4749]
def descEven : List Nat := [0x0, 0x2, 0x3, 0x5, 0xf66, 0x347, 0xe638, 0x1448, 0x2638]

theorem tabCells_length (m w : Nat) (ds : List Nat) (hw : 1 ≤ w) :
    (tabCells m w ds).length = ds.length * w + 1 := by
  rw [tabCells, List.length_append, List.length_flatMap]
  simp only [rowCells_length m w _ hw, List.map_const', List.sum_replicate, smul_eq_mul, List.length_singleton]

theorem tabWords_odd1 : wordsLE (pairWords (tabCells 7 43 descOdd)) = paddedFoldTable (row91 1) := by
  decide +kernel
theorem tabWords_odd3 : wordsLE (pairWords (tabCells 7 43 descOdd)) = paddedFoldTable (row91 3) := by
  decide +kernel
theorem tabWords_even : wordsLE (pairWords (tabCells 6 54 descEven ++ [0])) = paddedFoldTable (row91 0) := by
  decide +kernel

theorem half_of_dataAt {bs : List Byte} {base : Nat} {s : MachineState} (h : DataAt bs base s)
    (hb : base % 8 = 0) (hz : base + bs.length ≤ MEMORY_BYTES) (i : Nat) (hi : 8 * (i / 4) < bs.length) :
    s.getHalfword (W (base + 2 * i)) = extractHalfword (bytesToWordLE ((bs.drop (8 * (i / 4))).take 8)) (i % 4) := by
  have hmem := mem24
  unfold MachineState.getHalfword
  have e1 : alignToDword (W (base + 2 * i)) = W (base + 8 * (i / 4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [e1, h (i / 4) hi, byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]
  congr 1; omega

theorem Wrote.half {s t : MachineState} {base : Nat} {cs : List Nat} (w : Wrote s t base cs) {h : Nat}
    (hh : h % 2 = 0) (hz : h + 2 ≤ MEMORY_BYTES) (ho : h - h % 4 < base ∨ base + 4 * cs.length ≤ h - h % 4) :
    t.getHalfword (W h) = s.getHalfword (W h) := by
  have hm := mem24
  apply BitVec.eq_of_toNat_eq
  rw [half_w32 t hh hz, half_w32 s hh hz, w.out _ (by omega) (by omega) ho]

end ShrincsGolfCandidate.S2769.Machine.FoldGen
