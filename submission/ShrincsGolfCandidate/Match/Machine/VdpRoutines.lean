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
shrincs_block exitScanBlock := symRun {} exitScanCode 0x3078#64 2

def setRowCode : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0x00151713#32, 0x00770713#32,
  0xffc77713#32, 0x1bc00793#32, 0x00f76463#32, 0x00078713#32, 0x00000793#32, 0xf6dff1ef#32]
abbrev setRowACode : List (BitVec 32) := setRowCode.take 9
abbrev setRowClampCode : List (BitVec 32) := (setRowCode.drop 9).take 1
abbrev setRowBCode : List (BitVec 32) := setRowCode.drop 10
shrincs_block setRowABlock := symRun {} setRowACode 0x307c#64 10
shrincs_block setRowClampBlock := symRun {} setRowClampCode 0x30a0#64 2
shrincs_block setRowBBlock := symRun {} setRowBCode 0x30a4#64 3

def takeRowCode : List (BitVec 32) := [
  0x2a40006f#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x30ac#64 2

def copyExitCode : List (BitVec 32) := [
  0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x30c8#64 2

def runtimeCode := quadCode ++ exitScanCode ++ setRowCode ++ takeRowCode ++
  moveCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  scan : CodeAt im 0x3014 quadCode
  exit : CodeAt im 0x3078 exitScanCode
  row : CodeAt im 0x307c setRowCode
  take : CodeAt im 0x30ac takeRowCode
  copy : CodeAt im 0x30b0 moveCode
  done : CodeAt im 0x30c8 copyExitCode
  bulk : CodeAt im 0x3350 Bulk.code

theorem runtime_length : runtimeCode.length = 46 := by rfl

variable {im : Image}

theorem engine (hc : CodeAt im 0x3014 runtimeCode)
    (hb : CodeAt im 0x3350 Bulk.code) : Engine im :=
  ⟨CodeAt.sub hc 0 25 (by decide),CodeAt.sub hc 25 1 (by decide),
   CodeAt.sub hc 26 12 (by decide),CodeAt.sub hc 38 1 (by decide),
   CodeAt.sub hc 39 6 (by decide),CodeAt.sub hc 45 1 (by decide),hb⟩

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

def setRowSteps (w p k : Nat) : Nat :=
  if (2 * dpSpan w p (k + 1) + 7) / 4 * 4 < 444 then 11 else 12

private theorem round4_word {n : Nat} (hn : n ≤ 444) :
    ((W n <<< 1) + 7#64) &&& 0xfffffffffffffffc#64 = W (((2 * n + 7) / 4) * 4) := by
  have h : ∀ k : Fin 445, ((W k.val <<< 1) + 7#64) &&& 0xfffffffffffffffc#64 = W (((2 * k.val + 7) / 4) * 4) := by
    decide
  exact h ⟨n, by omega⟩

theorem row_start (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x307c) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (hn : s.getReg .x10 = W (dpSpan w p (k+1))) :
    ∃ u, Steps im s (setRowSteps w p k) (setRowSteps w p k) u ∧ u.pc = 0x3014 ∧
      u.getReg .x3 = 0x30ac ∧ u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W (scratch (k+1)) ∧
      ScanRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (evalCells w p k) 0 ∧
      (∀ q, u.getMem q = s.getMem q) := by
  have hcA : CodeAt im 0x307c setRowACode := CodeAt.sub hc.row 0 9 (by decide)
  have hcC : CodeAt im 0x30a0 setRowClampCode := CodeAt.sub hc.row 9 1 (by decide)
  have hcB : CodeAt im 0x30a4 setRowBCode := CodeAt.sub hc.row 10 2 (by decide)
  have hsp : dpSpan w p (k+1) ≤ 444 := min_le_left ..
  have stA := symRun_sound setRowABlock hcA s hp trivial
  let u1 := setRowABlock.res.toState s
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  have u1_x14 : u1.getReg .x14 = W (((2 * dpSpan w p (k+1) + 7) / 4) * 4) := by
    simp only [u1, Result.toState_getReg, setRowABlock.res, RegFile.get, E.eval, BinOp.eval, hn]
    exact round4_word hsp
  have hult : (u1.getReg .x14).ult 444#64 = decide ((2 * dpSpan w p (k+1) + 7) / 4 * 4 < 444) := by
    rw [u1_x14, BitVec.ult, W, bv_ofNat_toNat_of_lt (by omega)]
    rfl
  unfold setRowSteps
  by_cases hlt : (2 * dpSpan w p (k + 1) + 7) / 4 * 4 < 444
  · rw [if_pos hlt]
    have u1_pc : u1.pc = 0x30a4 := by
      change (if (((s.getReg .x10 <<< 1) + 7#64) &&& 0xfffffffffffffffc#64).ult 444#64 then _ else _) = _
      have eq14 : ((s.getReg .x10 <<< 1) + 7#64) &&& 0xfffffffffffffffc#64 = u1.getReg .x14 := rfl
      rw [eq14, hult, decide_eq_true hlt]; rfl
    have stB := symRun_sound setRowBBlock hcB u1 u1_pc trivial
    have hev : evalCells w p k = (2 * dpSpan w p (k + 1) + 7) / 4 * 4 := by
      unfold evalCells evalQuads; omega
    refine ⟨_, stA.trans stB, rfl, rfl, rfl, rfl, rfl, e, ⟨ha, hb, e, ?_, rfl⟩, fun _ => rfl⟩
    rw [hev]; exact u1_x14
  · rw [if_neg hlt]
    have u1_pc : u1.pc = 0x30a0 := by
      change (if (((s.getReg .x10 <<< 1) + 7#64) &&& 0xfffffffffffffffc#64).ult 444#64 then _ else _) = _
      have eq14 : ((s.getReg .x10 <<< 1) + 7#64) &&& 0xfffffffffffffffc#64 = u1.getReg .x14 := rfl
      rw [eq14, hult, decide_eq_false hlt]; rfl
    have stC := symRun_sound setRowClampBlock hcC u1 u1_pc trivial
    let u2 := setRowClampBlock.res.toState u1
    have stB := symRun_sound setRowBBlock hcB u2 rfl trivial
    have hev : evalCells w p k = 444 := by
      unfold evalCells evalQuads; omega
    refine ⟨_, (stA.trans stC).trans stB, rfl, rfl, rfl, rfl, rfl, e, ⟨ha, hb, e, ?_, rfl⟩, fun _ => rfl⟩
    rw [hev]; rfl

/-- Evaluate the active prefix of row `k+1`, reusing trailing zeroes in scratch. -/
theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x307c) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (hn : s.getReg .x10 = W (dpSpan w p (k+1)))
    (h : CellRow s w p k) (pad : Pad s)
    (zt : ∀ i, evalCells w p k ≤ i → i < 444 → s.getMem (W (scratch (k+1) + 8*i)) = 0#64)
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (setRowSteps w p k + 25 * evalQuads w p k + 1)
        (setRowSteps w p k + 25 * evalQuads w p k + 1) t ∧ t.pc = 0x30ac ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  obtain ⟨u,su,up,u3,u1,u9,u10,u11,ur,um⟩ := row_start hc hp ha hb hn
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  have zu : ∀ i, evalCells w p k ≤ i → i < 444 → u.getMem (W (scratch (k+1) + 8*i)) = 0#64 :=
    fun i h1 h2 => (um _).trans (zt i h1 h2)
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan up ur hu pu zu hw lim hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  refine ⟨_,(su.trans uv).trans ret,?_,(vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,(vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,?_,fun q hq => (vm q hq).trans (um q)⟩
  · change v.getReg .x3 &&& ~~~1#64 = _
    rw [vr .x3 (by decide),u3]
    rfl
  · exact fun i hi => vw i hi

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x30ac) (ha : s.getReg .x11 = W (scratch k))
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
  obtain ⟨v,uv,vp,v1,v11,v9,vw,vm⟩ := Bulk.copy_run hc.bulk hc.copy (dpSpan w p k)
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
