-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Adapt the bounded verifier rows from sharpbound PR 1010 to the PR 1008 rank generator and PR 998 fold generator.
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
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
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
shrincs_block exitScanBlock := symRun {} exitScanCode 0x2f80#64 2

def setRowCode : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0x00151713#32,
  0xffc77713#32, 0xe4870793#32, 0x43f7d813#32, 0x0107f7b3#32, 0x1bc78713#32,
  0x00000793#32, 0xf6dff1ef#32]
shrincs_block setRowBlock := symRun {} setRowCode 0x2f84#64 13

def takeRowCode : List (BitVec 32) := [
  0x2dc0006f#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x2fb4#64 2

def copyExitCode : List (BitVec 32) := [
  0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x2fd0#64 2

def runtimeCode := quadCode ++ exitScanCode ++ setRowCode ++ takeRowCode ++
  moveCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  scan : CodeAt im 0x2f1c quadCode
  exit : CodeAt im 0x2f80 exitScanCode
  row : CodeAt im 0x2f84 setRowCode
  take : CodeAt im 0x2fb4 takeRowCode
  copy : CodeAt im 0x2fb8 moveCode
  done : CodeAt im 0x2fd0 copyExitCode
  bulk : CodeAt im 0x3290 Bulk.code

theorem runtime_length : runtimeCode.length = 46 := by rfl

variable {im : Image}

theorem engine (hc : CodeAt im 0x2f1c runtimeCode)
    (hb : CodeAt im 0x3290 Bulk.code) : Engine im :=
  ⟨CodeAt.sub hc 0 25 (by decide),CodeAt.sub hc 25 1 (by decide),
   CodeAt.sub hc 26 12 (by decide),CodeAt.sub hc 38 1 (by decide),
   CodeAt.sub hc 39 6 (by decide),CodeAt.sub hc 45 1 (by decide),hb⟩

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

private theorem setRow_x14 (span : Nat) (hspan : span ≤ 444) :
    let x := ((W span <<< 1) &&& 0xfffffffffffffffc#64) + 0xfffffffffffffe48#64
    (x &&& x.sshiftRight 63) + 444#64 = W (4 * rowQuads span) := by
  have : ∀ n : Fin 445,
      let x := ((W n.val <<< 1) &&& 0xfffffffffffffffc#64) + 0xfffffffffffffe48#64
      (x &&& x.sshiftRight 63) + 444#64 = W (4 * rowQuads n.val) := by decide +kernel
  exact this ⟨span, by omega⟩

theorem row_start (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2f84) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (hspan : s.getReg .x10 = W (dpSpan w p (k+1))) :
    ∃ u, Steps im s 12 12 u ∧ u.pc = 0x2f1c ∧ u.getReg .x3 = 0x2fb4 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W (scratch (k+1)) ∧
      u.getReg .x22 = s.getReg .x22 ∧ u.getReg .x23 = s.getReg .x23 ∧
      ScanRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1))
        (4 * rowQuads (dpSpan w p (k+1))) 0 ∧
      (∀ q, u.getMem q = s.getMem q) := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  have h14 : (setRowBlock.res.toState s).getReg .x14 = W (4 * rowQuads (dpSpan w p (k+1))) := by
    simp only [Result.toState_getReg, setRowBlock.res, RegFile.get, E.eval, BinOp.eval, hspan]
    exact setRow_x14 _ (spanBounds w p (k+1)).2
  exact ⟨_,st,rfl,rfl,rfl,rfl,rfl,e,rfl,rfl,⟨ha,hb,e,h14,rfl⟩,fun _ => rfl⟩

/-- Evaluate the active prefix of row k+1 (up to 4 * rowQuads cells) and rely on
existing zero tail above it. -/
theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2f84) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (hspan : s.getReg .x10 = W (dpSpan w p (k+1)))
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (hzero : ∀ i, 4 * rowQuads (dpSpan w p (k+1)) ≤ i → i < 444 →
      s.getMem (W (scratch (k+1) + 8*i)) = 0#64) :
    ∃ t, Steps im s (13 + 25 * rowQuads (dpSpan w p (k+1)))
        (13 + 25 * rowQuads (dpSpan w p (k+1))) t ∧
      t.pc = 0x2fb4 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = W (scratch (k+1)) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      CellRow t w p (k+1) ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+32*rowQuads (dpSpan w p (k+1)))] s t := by
  obtain ⟨u,su,up,u3,u1,u9,u10,u11,u22,u23,ur,um⟩ := row_start hc hp ha hb hspan
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  have hz : ∀ i, 4 * rowQuads (dpSpan w p (k+1)) ≤ i → i < 444 →
      u.getMem (W (scratch (k+1) + 8*i)) = 0#64 := fun i h1 h2 => (um _).trans (hzero i h1 h2)
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan up ur hu pu hw lim hk
    (Nat.min_le_left _ _) (rowQuads_cov hk) hz
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have hsteps : Steps im s (12 + 25 * rowQuads (dpSpan w p (k+1)) + 1)
      (12 + 25 * rowQuads (dpSpan w p (k+1)) + 1) _ := (su.trans uv).trans ret
  rw [show 12 + 25 * rowQuads (dpSpan w p (k+1)) + 1 =
      13 + 25 * rowQuads (dpSpan w p (k+1)) by omega] at hsteps
  refine ⟨_,hsteps,?_,(vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,(vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,
    (vr .x22 (by decide)).trans u22,(vr .x23 (by decide)).trans u23,
    ?_,fun q hq => (vm q hq).trans (um q)⟩
  · change v.getReg .x3 &&& ~~~1#64 = _
    rw [vr .x3 (by decide),u3]
    rfl
  · exact fun i hi => vw i hi

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2fb4) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (Bulk.cost (dpSpan w p k)) (Bulk.cost (dpSpan w p k)) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      DataAt (segment w p k) d t ∧
      MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨v,uv,vp,vr,v9,vw,vm⟩ := Bulk.copy_run hc.bulk hc.copy (dpSpan w p k)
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
  refine ⟨_,run,?_,(vr .x11 (by decide)).trans ha,v9,
    vr .x22 (by decide),vr .x23 (by decide),?_,fun q hq => vm q hq⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide)]; rfl
  · exact emit_segment hw (fun i hi => (vw i hi).trans (h i (by omega)))



end ShrincsGolfCandidate.S2769.Machine.Vdp
