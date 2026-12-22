-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): runtime block 39 words (setRow, quad loop, `addi x8,x11,0`, plain copy, ret); `copyCost n = 6n+2`
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3338
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x337c
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3398
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): setRow puts x13 - 544 = scratch k + 3,552 (the source end) in x14; `evaluate` takes `Zero` for row k+1 and costs `quadCost w p k + 8` steps.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x33c8.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x33d8.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x33f0; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3408; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3414; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the bulk copy is at 0x3438; the jump to it follows; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the bulk copy is at 0x3430; the jump to it follows; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the bulk copy is at 0x3408; the jump to it follows; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the bulk copy is at 0x33c8 behind the longer rank install; the jump to it follows; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): setRow puts x13 + 1,776 in x14 for the end-pointer quad loop (evaluate 2,783 -> 2,673 steps); the bulk copy moved up by 56 words to 0x33a4 behind the longer rank install; the jump to it follows.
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
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Verifier four-cell scan and short row copy entry points.
import ShrincsGolfCandidate.Match.Machine.VdpBulk

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

/-- Yukon #7b (idea: RKursatV, submission 0ba8e4cd): the row routine's set-up falls into the quad loop
(no `jal x3`), the quad loop's exits fall into `addi x8,x11,0` and the plain copy loop (no `jalr x3`, no bulk copy). -/
def setRowCode : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0xde068713#32,
  0x00000793#32]
shrincs_block setRowBlock := symRun {} setRowCode 0x2bac#64 7

def takeRowCode : List (BitVec 32) := [
  0x00058413#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x2c28#64 2

def copyExitCode : List (BitVec 32) := [
  0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x2c44#64 2

def runtimeCode := setRowCode ++ quadCode ++ takeRowCode ++
  moveCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  row : CodeAt im 0x2bac setRowCode
  scan : CodeAt im 0x2bc4 quadCode
  take : CodeAt im 0x2c28 takeRowCode
  copy : CodeAt im 0x2c2c moveCode
  done : CodeAt im 0x2c44 copyExitCode

/-- Yukon #7b: the steps of one row copy of `n` dwords (`addi x8,x11,0`, the plain loop, `ret`). -/
def copyCost (n : Nat) := 6*n + 2

variable {im : Image}

theorem engine (hc : CodeAt im 0x2bac runtimeCode) : Engine im :=
  ⟨CodeAt.sub hc 0 6 (by decide),CodeAt.sub hc 6 25 (by decide),
   CodeAt.sub hc 31 1 (by decide),CodeAt.sub hc 32 6 (by decide),
   CodeAt.sub hc 38 1 (by decide)⟩

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

theorem row_start (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2bac) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k)) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = 0x2bc4 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W (scratch (k+1)) ∧
      QuadRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (scratch k+3552) 0 ∧
      (∀ q, u.getMem q = s.getMem q) := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  have f : (setRowBlock.res.toState s).getReg .x14 = W (scratch k+3552) := by
    change s.getReg .x11 + 3552#64 = _
    rw [ha]
    exact bv_ofNat_add _ 3552
  exact ⟨_,st,rfl,rfl,rfl,rfl,e,⟨ha,hb,e,f,rfl⟩,fun _ => rfl⟩

theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2bac) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (quadCost w p k + 6) (quadCost w p k + 6) t ∧ t.pc = 0x2c28 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = W (scratch (k+1)) ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  obtain ⟨u,su,up,u1,u9,u10,u11,ur,um⟩ := row_start hc hp ha hb
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  have zu : Zero u (k+1) (4*quads w p k) := fun i h1 h2 => (um _).trans (z i h1 h2)
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan up ur hu pu zu hw lim hk
  refine ⟨v,Steps.of_eq (su.trans uv) (by omega) (by omega),?_,(vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,(vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,fun i hi => vw i hi,fun q hq => (vm q hq).trans (um q)⟩
  rw [vp]
  rfl

/-- Yukon #7b: copy row `k` (`n` dwords from scratch k) with the plain loop and return. -/
theorem copy_row (hc : Engine im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x2c28) (ha : s.getReg .x11 = W a)
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W n) (pos : 0 < n)
    (aa : a%8=0) (ad : d%8=0) (na : a+8*n ≤ MEMORY_BYTES)
    (nd : d+8*n ≤ MEMORY_BYTES) (sep : Apart a d n) :
    ∃ t, Steps im s (copyCost n) (copyCost n) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*n) ∧ RegsPreserved Bulk.used s t ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  have upr : RegsPreserved Bulk.used s u := SymState.regsPreserved rfl s _
  have u8 : u.getReg .x8 = W a := ha
  obtain ⟨v,uv,vp,vr,v9,vw,vm⟩ := move_run hc.copy n (s:=u) (a:=a) (d:=d)
    (by rw [if_neg (by omega : n≠0)]; rfl) ⟨u8,hd,hn⟩ aa ad na nd sep
  have done := symRun_sound copyExitBlock hc.done v (by rw [vp]; rfl) trivial
  have dpr : RegsPreserved Bulk.used v (copyExitBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have run := (load.trans uv).trans done
  have e1 : takeRowBlock.res.steps = 1 := rfl
  have e2 : takeRowBlock.res.cycles = 1 := rfl
  have e3 : copyExitBlock.res.steps = 1 := rfl
  have e4 : copyExitBlock.res.cycles = 1 := rfl
  rw [e1,e2,e3,e4] at run
  have vr' : RegsPreserved Bulk.used u v := vr.mono (by decide)
  refine ⟨_,Steps.of_eq run (by unfold copyCost; omega) (by unfold copyCost; omega),?_,?_,v9,
    (upr.trans vr' (fun _ h => h) (fun _ h => h)).trans dpr (fun _ h => h) (fun _ h => h),
    fun i hi => (vw i hi),fun q hq => vm q hq⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide)]; rfl
  · change v.getReg .x11 = _
    rw [vr .x11 (by decide)]; rfl

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2c28) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (copyCost (dpSpan w p k)) (copyCost (dpSpan w p k)) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ DataAt (segment w p k) d t ∧
      MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨t,st,tp,t11,t9,_,tw,tm⟩ := copy_row hc hp ha hd hn hn1 (by unfold scratch;omega)
    ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (.inl (by unfold scratch;omega))
  exact ⟨t,st,tp,t11.trans ha,t9,emit_segment hw (fun i hi => (tw i hi).trans (h i (by omega))),tm⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
