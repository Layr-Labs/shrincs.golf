-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify L): the row routine and copy are at 0x2ed4..0x2f78 (the start-up code moved 88 words up).
-- Modified 2026-12-19 (Yukon, verify V1): the row routine at 0x3034 bounds the quad loop by the retained count in x10 (x14 = x13 + min(16 x10, 3,520), `turns`), falls into the loop at 0x305c, and the loop falls into the copy (`addi x8,x11,0` at 0x30bc, the 6-word loop at 0x30c0); the 4-way bulk copy is no longer used; `count_beyond`, `cells_zero`, `row_setup`; `evaluate` and `emit` carry the register frames.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the bulk copy moved down by 6 words to 0x33f0; the jump to it follows.
-- Modified 2026-12-18 (Yukon, verify tramp): the bulk copy moved down by 3 words to 0x3408; the jump to it follows.
-- Modified 2026-12-18 (Yukon, verify foldhole): the bulk copy moved down by 9 words to 0x3414; the jump to it follows.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the bulk copy is at 0x3438; the jump to it follows; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the bulk copy is at 0x3430; the jump to it follows; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the bulk copy is at 0x3408; the jump to it follows; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the bulk copy is at 0x33c8 behind the longer rank install; the jump to it follows; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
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

/-- Row set-up at 0x2ed4: `addi x8,x11,0 ; lui x13,1 ; addi x5,x13,-576 ; slli x14,x10,4 ;
bltu x14,x5,+8`, then `addi x14,x5,0` (the clamp to 3,520 bytes) and `add x13,x11,x13 ;
addi x11,x13,0 ; add x14,x13,x14 ; addi x15,x0,0`, falling into the quad loop at 0x2efc. -/
def rowACode : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0xdc068293#32, 0x00451713#32, 0x00576463#32]
shrincs_block rowABlock := symRun {} rowACode 0x2ed4#64 6

def clampCode : List (BitVec 32) := [0x00028713#32]
shrincs_block clampBlock := symRun {} clampCode 0x2ee8#64 2

def rowBCode : List (BitVec 32) := [0x00d586b3#32, 0x00068593#32, 0x00e68733#32, 0x00000793#32]
shrincs_block rowBBlock := symRun {} rowBCode 0x2eec#64 5

/-- The copy entry: the quad loop falls into it, the seed rows call it. -/
def takeRowCode : List (BitVec 32) := [
  0x00058413#32]
shrincs_block takeRowBlock := symRun {} takeRowCode 0x2f5c#64 2

def copyExitCode : List (BitVec 32) := [
  0x00008067#32]
shrincs_block copyExitBlock := symRun {} copyExitCode 0x2f78#64 2

def runtimeCode := rowACode ++ clampCode ++ rowBCode ++ quadLoop ++ takeRowCode ++
  moveCode ++ copyExitCode

structure Engine (im : Image) : Prop where
  rowA : CodeAt im 0x2ed4 rowACode
  clamp : CodeAt im 0x2ee8 clampCode
  rowB : CodeAt im 0x2eec rowBCode
  scan : CodeAt im 0x2efc quadLoop
  take : CodeAt im 0x2f5c takeRowCode
  copy : CodeAt im 0x2f60 moveCode
  done : CodeAt im 0x2f78 copyExitCode

theorem runtime_length : runtimeCode.length = 42 := by rfl

variable {im : Image}

theorem engine (hc : CodeAt im 0x2ed4 runtimeCode) : Engine im :=
  ⟨CodeAt.sub hc 0 5 (by decide),CodeAt.sub hc 5 1 (by decide),
   CodeAt.sub hc 6 4 (by decide),
   CodeAt.sub hc 10 24 (by decide),CodeAt.sub hc 34 1 (by decide),
   CodeAt.sub hc 35 6 (by decide),CodeAt.sub hc 41 1 (by decide)⟩

/-- Quads of a row whose copy keeps `n` words: `min (16 n) 3520 / 32 + 1`. -/
def turns (n : Nat) := min (16*n) 3520 / 32 + 1
def setupCost (n : Nat) := if 16*n < 3520 then 9 else 10
def evalCost (n : Nat) := setupCost n + 24*turns n
def emitCost (n : Nat) := 6*n + 2

theorem turns_le (n : Nat) : 1 ≤ turns n ∧ turns n ≤ 111 := by
  unfold turns; omega

theorem next_scratch (k : Nat) : W (scratch k) + 4096#64 = W (scratch (k+1)) := by
  unfold W
  rw [bv_ofNat_add (scratch k) 4096,
    show scratch k + 4096 = scratch (k+1) by unfold scratch; omega]

theorem degree_succ {w : Nat} (hw : 1 < w) (p k : Nat) :
    dpDegree w p (k+1) = dpDegree w p k + widthAt w p k - 1 := by
  unfold dpDegree widthAt
  have hX : k ≤ k*(w-1) := Nat.le_mul_of_pos_right k (by omega)
  rw [Nat.succ_mul]
  split <;> omega

/-- Counts vanish above the row's largest sum. -/
theorem count_beyond {w : Nat} (hw : 1 < w) (p : Nat) :
    ∀ k i, dpDegree w p k < i → WDp.count w p k i = 0
  | 0, i, h => by
    rw [WDp.count, Nat.zero_sub, cntCut, S2795.cntW, if_neg (by unfold dpDegree at h; omega)]
  | k+1, i, h => by
    rw [count_succ]
    apply Finset.sum_eq_zero
    intro d hd
    have := Finset.mem_range.1 hd
    have e := degree_succ hw p k
    unfold dc
    split
    · exact count_beyond hw p k _ (by omega)
    · rfl

/-- The cells a bounded row leaves alone hold zero counts. -/
theorem cells_zero {w : Nat} (hw : 1 < w) (p k : Nat) :
    ∀ i, 4*turns (dpSpan w p k) ≤ i → i < 444 → WDp.count w p k i = 0 := by
  intro i hi hl
  apply count_beyond hw p k
  unfold turns at hi
  unfold dpSpan at hi
  split_ifs at hi <;> omega

private theorem shl4 {m : Nat} (hm : m ≤ 444) : W m <<< ((4#64).toNat % 64) = W (16*m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show m < 2^64 by omega)]
  show m * 2^4 % 2^64 = 16*m % 2^64
  rw [Nat.mul_comm]

/-- Registers the row routine at 0x2ed4 may change before it reaches 0x2f5c. -/
def rowUsed : List Reg := [.x3,.x5,.x6,.x8,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21]

/-- Registers the set-up writes. -/
def setupUsed : List Reg := [.x5,.x8,.x11,.x13,.x14,.x15]

theorem row_setup (hc : Engine im) {s : MachineState} {k m : Nat}
    (hp : s.pc = 0x2ed4) (ha : s.getReg .x11 = W (scratch k)) (hn : s.getReg .x10 = W m)
    (hm : m ≤ 444) :
    ∃ u, Steps im s (setupCost m) (setupCost m) u ∧ u.pc = 0x2efc ∧
      u.getReg .x11 = W (scratch (k+1)) ∧ u.getReg .x8 = W (scratch k) ∧
      u.getReg .x13 = W (scratch (k+1)) ∧ u.getReg .x14 = W (scratch (k+1) + min (16*m) 3520) ∧
      u.getReg .x15 = 0#64 ∧
      RegsPreserved setupUsed s u ∧ (∀ q, u.getMem q = s.getMem q) := by
  have sa := symRun_sound rowABlock hc.rowA s hp trivial
  let a := rowABlock.res.toState s
  have a14 : a.getReg .x14 = W (16*m) := by
    change s.getReg .x10 <<< ((4#64).toNat % 64) = _
    rw [hn, shl4 hm]
  have apr : RegsPreserved setupUsed s a := SymState.regsPreserved rfl s _
  have cnd : (W (16*m)).ult 3520#64 = decide (16*m < 3520) := by
    simp only [BitVec.ult, W, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have fin : ∀ b : MachineState, b.pc = 0x2eec → b.getReg .x14 = W (min (16*m) 3520) →
      b.getReg .x11 = W (scratch k) → b.getReg .x13 = 4096#64 → b.getReg .x8 = W (scratch k) →
      RegsPreserved setupUsed s b → (∀ q, b.getMem q = s.getMem q) →
      ∃ u, Steps im b 4 4 u ∧ u.pc = 0x2efc ∧
        u.getReg .x11 = W (scratch (k+1)) ∧ u.getReg .x8 = W (scratch k) ∧
        u.getReg .x13 = W (scratch (k+1)) ∧ u.getReg .x14 = W (scratch (k+1) + min (16*m) 3520) ∧
        u.getReg .x15 = 0#64 ∧ RegsPreserved setupUsed s u ∧ (∀ q, u.getMem q = s.getMem q) := by
    intro b bp b14 b11 b13 b8 bpr bm
    have sb := symRun_sound rowBBlock hc.rowB b bp trivial
    have e13 : b.getReg .x11 + b.getReg .x13 = W (scratch (k+1)) := by
      rw [b11,b13]; exact next_scratch k
    refine ⟨_,sb,rfl,e13,b8,e13,?_,rfl,
      bpr.trans (SymState.regsPreserved rfl b _) (fun _ h => h) (fun _ h => h),fun q => bm q⟩
    change (b.getReg .x11 + b.getReg .x13) + b.getReg .x14 = _
    rw [e13,b14,W,W,W,bv_ofNat_add]
  by_cases c : 16*m < 3520
  · have ap : a.pc = 0x2eec := by
      simp only [a,Result.toState_pc,rowABlock.res,E.eval,BinOp.eval,CmpOp.eval]
      simp only [hn,shl4 hm,cnd,c,decide_true,if_true] <;> rfl
    obtain ⟨u,au,up,u11,u8,u13,u14,u15,upr,um⟩ := fin a ap
      (by rw [a14,min_eq_left (by omega)]) ((show a.getReg .x11 = s.getReg .x11 from rfl).trans ha) rfl
      (by change s.getReg .x11 = _; exact ha) apr (fun _ => rfl)
    refine ⟨u,Steps.of_eq (sa.trans au) ?_ ?_,up,u11,u8,u13,u14,u15,upr,um⟩
    · unfold setupCost; rw [if_pos c]; rfl
    · unfold setupCost; rw [if_pos c]; rfl
  · have ap : a.pc = 0x2ee8 := by
      simp only [a,Result.toState_pc,rowABlock.res,E.eval,BinOp.eval,CmpOp.eval]
      simp only [hn,shl4 hm,cnd,c,decide_false,Bool.false_eq_true,if_false] <;> rfl
    have sc := symRun_sound clampBlock hc.clamp a ap trivial
    let b := clampBlock.res.toState a
    obtain ⟨u,bu,up,u11,u8,u13,u14,u15,upr,um⟩ := fin b rfl
      (by rw [min_eq_right (by omega)]; rfl) ((show a.getReg .x11 = s.getReg .x11 from rfl).trans ha) rfl
      (by change s.getReg .x11 = _; exact ha)
      (apr.trans (SymState.regsPreserved rfl a _) (fun _ h => h) (fun _ h => h)) (fun _ => rfl)
    refine ⟨u,Steps.of_eq ((sa.trans sc).trans bu) ?_ ?_,up,u11,u8,u13,u14,u15,upr,um⟩
    · unfold setupCost; rw [if_neg c]; rfl
    · unfold setupCost; rw [if_neg c]; rfl


/-- Evaluate the first `4 * turns` coefficients of row k+1 (x10 holds its retained count). The
rest of the row is zero: those counts vanish and `stale` says the memory holds zero there. -/
theorem evaluate (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2ed4) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (hn : s.getReg .x10 = W (dpSpan w p (k+1)))
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (stale : ∀ i, 4*turns (dpSpan w p (k+1)) ≤ i → i < 444 →
      s.getMem (W (scratch (k+1) + 8*i)) = 0#64) :
    ∃ t, Steps im s (evalCost (dpSpan w p (k+1))) (evalCost (dpSpan w p (k+1))) t ∧
      t.pc = 0x2f5c ∧ t.getReg .x11 = W (scratch (k+1)) ∧ RegsPreserved rowUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  obtain ⟨n1,n2⟩ := spanBounds w p (k+1)
  obtain ⟨u,su,up,u11,u8,u13,u14,u15,upr,um⟩ := row_setup hc hp ha hn n2
  have ur : QuadRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1))
      (scratch (k+1) + min (16*dpSpan w p (k+1)) 3520) 0 :=
    ⟨u8,(upr .x12 (by decide)).trans hb,u13,u14,u15⟩
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  have tn := turns_le (dpSpan w p (k+1))
  have t1 : 32*turns (dpSpan w p (k+1)) ≤ min (16*dpSpan w p (k+1)) 3520 + 32 ∧
      min (16*dpSpan w p (k+1)) 3520 < 32*turns (dpSpan w p (k+1)) := by
    unfold turns; omega
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row (n := turns (dpSpan w p (k+1))) hc.scan up tn.1 tn.2 ur
    (by omega) (by omega) hu pu hw lim hk
    (fun i h1 h2 => (um _).trans (stale i h1 h2)) (cells_zero hw p (k+1))
  refine ⟨v,Steps.of_eq (su.trans uv) (by unfold evalCost; rfl) (by unfold evalCost; rfl),
    by rw [vp]; rfl,(vr .x11 (by decide)).trans u11,
    upr.trans vr (by decide) (by decide),vw,
    fun q hq => (vm q hq).trans (um q)⟩

theorem emit (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2f5c) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (emitCost (dpSpan w p k)) (emitCost (dpSpan w p k)) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ RegsPreserved moveUsed s t ∧
      DataAt (segment w p k) d t ∧ MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  have upr : RegsPreserved moveUsed s u := SymState.regsPreserved rfl s _
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨v,uv,vp,vr,v9,vw,vm⟩ := move_run hc.copy (dpSpan w p k) (s:=u) (a:=scratch k) (d:=d)
    (by rw [if_neg (by omega)]; rfl) ⟨(show u.getReg .x8 = s.getReg .x11 from rfl).trans ha,hd,hn⟩
    (by unfold scratch;omega) ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (by unfold Apart scratch;omega)
  have done := symRun_sound copyExitBlock hc.done v (by rw [vp]; rfl) trivial
  have dpr : RegsPreserved moveUsed v (copyExitBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have run := (load.trans uv).trans done
  have n1 : takeRowBlock.res.steps = 1 := rfl
  have n2 : copyExitBlock.res.steps = 1 := rfl
  have c1 : takeRowBlock.res.cycles = 1 := rfl
  have c2 : copyExitBlock.res.cycles = 1 := rfl
  rw [n1,n2,c1,c2] at run
  refine ⟨_,Steps.of_eq run (by unfold emitCost; omega) (by unfold emitCost; omega),?_,
    (dpr .x11 (by decide)).trans ((vr .x11 (by decide)).trans ha),v9,
    (upr.trans vr (fun _ h => h) (fun _ h => h)).trans dpr (fun _ h => h) (fun _ h => h),
    ?_,fun q hq => vm q hq⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide)]; rfl
  · exact emit_segment hw (fun i hi => (vw i hi).trans (h i (by omega)))

end ShrincsGolfCandidate.S2769.Machine.Vdp
