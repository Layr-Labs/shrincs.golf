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

def exitScanCode : List (BitVec 32) := [
  0x00018067#32]
shrincs_block exitScanBlock := symRun {} exitScanCode 0x3098#64 2

def setRowCode : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0xde068713#32,
  0x00000793#32, 0xf81ff1ef#32]
shrincs_block setRowBlock := symRun {} setRowCode 0x309c#64 8

def takeRowCode : List (BitVec 32) := [
  0x3100006f#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x30b8#64 2

def copyExitCode : List (BitVec 32) := [
  0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x30d4#64 2

def runtimeCode := quadCode ++ exitScanCode ++ setRowCode ++ takeRowCode ++
  moveCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  scan : CodeAt im 0x3034 quadCode
  exit : CodeAt im 0x3098 exitScanCode
  row : CodeAt im 0x309c setRowCode
  take : CodeAt im 0x30b8 takeRowCode
  copy : CodeAt im 0x30bc moveCode
  done : CodeAt im 0x30d4 copyExitCode
  bulk : CodeAt im 0x33c8 Bulk.code

theorem runtime_length : runtimeCode.length = 41 := by rfl

variable {im : Image}

theorem engine (hc : CodeAt im 0x3034 runtimeCode)
    (hb : CodeAt im 0x33c8 Bulk.code) : Engine im :=
  ⟨CodeAt.sub hc 0 25 (by decide),CodeAt.sub hc 25 1 (by decide),
   CodeAt.sub hc 26 7 (by decide),CodeAt.sub hc 33 1 (by decide),
   CodeAt.sub hc 34 6 (by decide),CodeAt.sub hc 40 1 (by decide),hb⟩

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

theorem row_start (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x309c) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k)) :
    ∃ u, Steps im s 7 7 u ∧ u.pc = 0x3034 ∧ u.getReg .x3 = 0x30b8 ∧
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
  exact ⟨_,st,rfl,rfl,rfl,rfl,rfl,e,⟨ha,hb,e,f,rfl⟩,fun _ => rfl⟩

/-- Evaluate all 444 coefficients. The compact destination takes the
exact prefix requested by the existing symmetric table layout. -/
theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x309c) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (quadCost w p k + 8) (quadCost w p k + 8) t ∧ t.pc = 0x30b8 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = W (scratch (k+1)) ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  obtain ⟨u,su,up,u3,u1,u9,u10,u11,ur,um⟩ := row_start hc hp ha hb
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  have zu : Zero u (k+1) (4*quads w p k) := fun i h1 h2 => (um _).trans (z i h1 h2)
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan up ur hu pu zu hw lim hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have e1 : exitScanBlock.res.steps = 1 := rfl
  have e2 : exitScanBlock.res.cycles = 1 := rfl
  rw [e1,e2] at ret
  refine ⟨_,Steps.of_eq ((su.trans uv).trans ret) (by omega) (by omega),?_,(vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,(vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,?_,fun q hq => (vm q hq).trans (um q)⟩
  · change v.getReg .x3 &&& ~~~1#64 = _
    rw [vr .x3 (by decide),u3]
    rfl
  · exact fun i hi => vw i hi

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x30b8) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (Bulk.cost (dpSpan w p k)) (Bulk.cost (dpSpan w p k)) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ DataAt (segment w p k) d t ∧
      MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨v,uv,vp,_,v1,v11,v9,vw,vm⟩ := Bulk.copy_run hc.bulk hc.copy (dpSpan w p k)
    (s:=u) (a:=scratch k) (d:=d) rfl ha hd hn hn1 (by unfold scratch;omega)
    ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (.inl (by unfold scratch;omega))
  have done := symRun_sound copyExitBlock hc.done v vp trivial
  have run := (load.trans uv).trans done
  let n := dpSpan w p k
  have eq : 1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1 = Bulk.cost n := by
    unfold Bulk.cost;omega
  change Steps im s (1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1)
    (1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1) _ at run
  rw [eq] at run
  refine ⟨_,run,?_,v11.trans ha,v9,?_,fun q hq => vm q hq⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [v1]; rfl
  · exact emit_segment hw (fun i hi => (vw i hi).trans (h i (by omega)))



end ShrincsGolfCandidate.S2769.Machine.Vdp
