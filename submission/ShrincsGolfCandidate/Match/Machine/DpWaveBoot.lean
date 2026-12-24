-- S=2,753 DP/Fold/Rank boot wave:
--   Sign:   appends signBootCode (220 words = 880 B at 0x7dc8, entry 0x7de0) and drops
--           folds (3,504 B -> 1,264 B FoldStream.src), tables (34,096 B -> 0 B via DpBoot),
--           and fixedTail (12,432 B -> 1,248 B RankBoot.sgCompact).
--           Sign: 119,048 B -> 72,408 B (-46,640 B).
--   Verify: appends verifyBootCode (149 words = 596 B at 0x34d4, entry 0x34ec) and drops
--           the 4,896 B zero gap in verifyDisk, folds (-> 1,264 B src), and fixedTail
--           (-> 1,248 B sgCompact).
--           Verify: 100,372 B -> 82,648 B (-17,724 B), +71,712 boot cycles (<= 106,032 headroom).
--   Total:  226,760 B -> 162,396 B (-64,364 B).
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.FoldStream
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.DpWaveBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-! ### Shared 6-word qword copy helper: `copy(x8=src, x9=dst, x10=end)` -/

def copyHelper : List (BitVec 32) := [
  0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32,
  0xfea418e3#32, 0x00008067#32]

theorem copyHelper_len : copyHelper.length = 6 := rfl

shrincs_block copyStepBlock := symRun {} (copyHelper.take 5) 0x1000#64 6

/-- Induction lemma for `copyHelper(x8=src, x9=dst, x10=src+8*n)`.
Copies `n` 8-byte words from `src` to `dst` in `5*n + 1` steps/cycles,
preserving all memory outside `[dst, dst + 8*n)`. -/
theorem copyHelper_run {im : Image} {pc : Word} (hc : CodeAt im pc copyHelper)
    (n : Nat) {s : MachineState} {src dst : Nat}
    (hp : s.pc = pc) (hsrc : s.getReg .x8 = W src) (hdst : s.getReg .x9 = W dst)
    (hlim : s.getReg .x10 = W (src + 8 * n)) (hn : 0 < n)
    (asrc : src % 8 = 0) (adst : dst % 8 = 0)
    (bs : src + 8 * n ≤ MEMORY_BYTES) (bd : dst + 8 * n ≤ MEMORY_BYTES)
    (sep : dst ≤ src ∨ src + 8 * n ≤ dst) :
    ∃ t, Steps im s (5 * n + 1) (5 * n + 1) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x8 = W (src + 8 * n) ∧ t.getReg .x9 = W (dst + 8 * n) ∧
      t.getReg .x1 = s.getReg .x1 ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
      MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hstep : CodeAt im pc (copyHelper.take 5) := by
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.drop_zero] using
      CodeAt.sub hc 0 5 (by decide)
  have hret : CodeAt im (pc + 20#64) [0x00008067#32] :=
    CodeAt.sub hc 5 1 (by decide)
  have go : ∀ k {u : MachineState} {i : Nat}, i + k = n → 0 < k →
      u.pc = pc → u.getReg .x8 = W (src + 8 * i) → u.getReg .x9 = W (dst + 8 * i) →
      u.getReg .x10 = W (src + 8 * n) →
      ∃ t, Steps im u (5 * k) (5 * k) t ∧ t.pc = pc + 20#64 ∧
        t.getReg .x8 = W (src + 8 * n) ∧ t.getReg .x9 = W (dst + 8 * n) ∧
        t.getReg .x1 = u.getReg .x1 ∧
        (∀ j, i ≤ j → j < n → t.getMem (W (dst + 8 * j)) = u.getMem (W (src + 8 * j))) ∧
        MemEqOutside [(dst + 8 * i, dst + 8 * n)] u t := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ k ih =>
      intro u i hik _ up u8 u9 u10
      have hi : i < n := by omega
      have vsrc : accessValid (W (src + 8 * i) + 0#64) 8 = true :=
        safeWord (a := src + 8 * i) (off := 0) (by omega) (by decide)
          (by unfold MEMORY_BYTES at bs ⊢; omega)
      have vdst : accessValid (W (dst + 8 * i) + 0#64) 8 = true :=
        safeWord (a := dst + 8 * i) (off := 0) (by omega) (by decide)
          (by unfold MEMORY_BYTES at bd ⊢; omega)
      have run := symRun_reloc copyStepBlock rfl hstep u up (by
        simp only [Result.obligs, copyStepBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, u8, u9, vsrc, vdst, and_self])
      let q := copyStepBlock.res.pc.eval u + (pc - 0x1000#64)
      let v := copyStepBlock.res.st.toState u q
      have v8 : v.getReg .x8 = W (src + 8 * (i + 1)) := by
        change u.getReg .x8 + 8#64 = _
        rw [u8, show src + 8 * (i + 1) = src + 8 * i + 8 by omega]
        exact bv_ofNat_add _ 8
      have v9 : v.getReg .x9 = W (dst + 8 * (i + 1)) := by
        change u.getReg .x9 + 8#64 = _
        rw [u9, show dst + 8 * (i + 1) = dst + 8 * i + 8 by omega]
        exact bv_ofNat_add _ 8
      have v10 : v.getReg .x10 = W (src + 8 * n) := u10
      have v1 : v.getReg .x1 = u.getReg .x1 := rfl
      have vw : v.getMem (W (dst + 8 * i)) = u.getMem (W (src + 8 * i)) := by
        rw [show v = copyStepBlock.res.st.toState u q from rfl, SymState.toState_getMem]
        simp only [copyStepBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, u8, u9,
          BitVec.add_zero, if_true]
      have vm : MemEqOutside [(dst + 8 * i, dst + 8 * (i + 1))] u v := by
        rw [show dst + 8 * (i + 1) = dst + 8 * i + 8 by omega]
        apply region u q .x9 u9 (len := 8) (by unfold MEMORY_BYTES at bd ⊢; omega)
        intro kv hk
        simp only [copyStepBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      have finish : u.getReg .x8 + 8#64 = u.getReg .x10 ↔ i + 1 = n := by
        rw [show u.getReg .x8 + 8#64 = W (src + 8 * (i + 1)) from v8, u10, ← BitVec.toNat_inj]
        unfold W
        rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bs; omega),
            bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bs; omega)]
        omega
      have vp : v.pc = if i + 1 = n then pc + 20#64 else pc := by
        dsimp only [v, SymState.toState_pc, q]
        simp only [copyStepBlock.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, finish]
        split_ifs
        · simpa using bv_reloc_off pc 0#64 4116#64 20#64 rfl
        · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
      cases k with
      | zero =>
        have eq : i + 1 = n := by omega
        rw [if_pos eq] at vp
        refine ⟨v, run, vp, by rwa [eq] at v8, by rwa [eq] at v9, v1, ?_, ?_⟩
        · intro j hj lj
          obtain rfl : j = i := by omega
          exact vw
        · simpa only [eq] using vm
      | succ k =>
        have ne : i + 1 ≠ n := by omega
        rw [if_neg ne] at vp
        obtain ⟨t, vt, tp, t8, t9, t1, tw, tm⟩ := ih (u := v) (i := i + 1) (by omega) (by omega) vp v8 v9 v10
        rw [show 5 * (k + 1 + 1) = 5 + 5 * (k + 1) by omega]
        refine ⟨t, run.trans vt, tp, t8, t9, t1.trans v1, ?_, ?_⟩
        · intro j hj lj
          by_cases hji : j = i
          · subst j
            rw [DpBoot.read_away tm (by unfold MEMORY_BYTES at bd ⊢; omega) (.inl (by omega))]
            exact vw
          · have hsrc_eq : v.getMem (W (src + 8 * j)) = u.getMem (W (src + 8 * j)) :=
              DpBoot.read_away vm (by unfold MEMORY_BYTES at bs ⊢; omega) (by omega)
            exact (tw j (by omega) lj).trans hsrc_eq
        · intro a ha
          simp only [List.forall_mem_singleton] at ha
          exact (tm a (by simp; omega)).trans (vm a (by simp; omega))
  obtain ⟨u, su, up, u8, u9, u1, uw, um⟩ := go n (u := s) (i := 0) (by omega) hn hp
    (by simpa using hsrc) (by simpa using hdst) hlim
  have sr := Steps.of_ret hret 0 rfl u (by simpa using up)
  refine ⟨_, su.trans sr, ?_, u8, u9, u1, fun i hi => uw i (Nat.zero_le _) hi, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [u1]
  · intro a ha
    change u.getMem a = s.getMem a
    exact um a (by simpa only [Nat.mul_zero, Nat.add_zero] using ha)

/-! ### Relocated DpBoot table generator schedule (44 words; 3 dead slot words dropped, 9 jal offsets +12) -/

def dpSchedReloc : List (BitVec 32) := [
  0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32, 0x00100513#32, 0xfc5ff0ef#32,
  0x01600513#32, 0x0e800293#32, 0xea858613#32, 0xf99ff0ef#32, 0x01550513#32, 0xfe551ae3#32, 0xea858613#32, 0x18f00513#32,
  0xf85ff0ef#32, 0x00fea5b7#32, 0x80058593#32, 0xeb058613#32, 0x0d200513#32, 0xf71ff0ef#32, 0xeb058613#32, 0x18f00513#32,
  0xf65ff0ef#32, 0x00fe15b7#32, 0x80058593#32, 0x00100513#32, 0xf71ff0ef#32, 0x01b00513#32, 0x01b00313#32, 0x03500393#32,
  0x10a00293#32, 0xe5058613#32, 0xf3dff0ef#32, 0x00650533#32, 0x40638333#32, 0xfe5518e3#32, 0xe5058613#32, 0x1bc00513#32,
  0xf25ff0ef#32, 0xe5858613#32, 0x1bc00513#32, 0xf19ff0ef#32]

theorem dpSchedReloc_len : dpSchedReloc.length = 44 := rfl

/-! ### Relocated DpBoot engine at `0x7e24` and `tables_run_reloc` (reusing PC-polymorphic `DpBoot.scan_run`) -/

section RelocDp

open DpBoot (scratch Pad CellRow Work RowGrp segment chunks groupCost runCost tog
  plain_length plain_cycles tailB_length tailB_cycles broad_length broad_cycles
  plain_bytes middle_bytes broad_bytes table_bytes tail_start
  loopA_spans loopA_last loopC_spans loopC_last spanBounds next_scratch negEight
  addr addr_succ stepCode stepKCode stepBlock stepKBlock step_indep stepK_indep
  tog_succ tog_le loopCost loopKCost
  exitScanCode setRowCode takeRowCode setCopyCode copyExitCode
  build_row copy_run emit_segment read_away join_groups split_data middle tables
  block0 wp_zero chunks_len_eq chunks_len8 chunks_size chunks_pack)

-- Concrete-PC symbolic blocks at relocated base 0x7e24 (so JAL link registers x3/x1 are exact).
shrincs_block setRowBlockR := symRun {} setRowCode 0x7e50#64 8
shrincs_block takeRowBlockR := symRun {} takeRowCode 0x7e6c#64 2
shrincs_block setCopyBlockR := symRun {} setCopyCode 0x7e70#64 6
shrincs_block copyExitBlockR := symRun {} copyExitCode 0x7e84#64 3

/-- Relocated `dpSchedReloc` schedule slice definitions at `0x7e8c`. -/
def contReloc : List (BitVec 32) := dpSchedReloc.take 6
def seedAReloc : List (BitVec 32) := (dpSchedReloc.drop 6).take 2
def setAReloc : List (BitVec 32) := (dpSchedReloc.drop 8).take 2
def loopAReloc : List (BitVec 32) := (dpSchedReloc.drop 10).take 4
def lastAReloc : List (BitVec 32) := (dpSchedReloc.drop 14).take 3
def resumeBReloc : List (BitVec 32) := (dpSchedReloc.drop 17).take 2
def tailBReloc : List (BitVec 32) := (dpSchedReloc.drop 19).take 6
def resumeCReloc : List (BitVec 32) := (dpSchedReloc.drop 25).take 2
def seedCReloc : List (BitVec 32) := (dpSchedReloc.drop 27).take 2
def setCReloc : List (BitVec 32) := (dpSchedReloc.drop 29).take 4
def loopCReloc : List (BitVec 32) := (dpSchedReloc.drop 33).take 5
def lastCReloc : List (BitVec 32) := (dpSchedReloc.drop 38).take 6

shrincs_block contBlockR := symRun {} contReloc 0x7e8c#64 7
shrincs_block seedABlockR := symRun {} seedAReloc 0x7ea4#64 3
shrincs_block setABlockR := symRun {} setAReloc 0x7eac#64 3
shrincs_block resumeBBlockR := symRun {} resumeBReloc 0x7ed0#64 3
shrincs_block resumeCBlockR := symRun {} resumeCReloc 0x7ef0#64 3
shrincs_block seedCBlockR := symRun {} seedCReloc 0x7ef8#64 3
shrincs_block setCBlockR := symRun {} setCReloc 0x7f00#64 5

shrincs_block exitScanBlockR := symRun {} exitScanCode 0x7e4c#64 2

structure EngineReloc (im : Image) : Prop where
  scan : CodeAt im 0x7e24 DpBoot.scanCode
  exit : CodeAt im 0x7e4c exitScanCode
  row : CodeAt im 0x7e50 setRowCode
  take : CodeAt im 0x7e6c takeRowCode
  copy : CodeAt im 0x7e70 setCopyCode
  done : CodeAt im 0x7e84 copyExitCode

theorem engineReloc {im : Image} (hc : CodeAt im 0x7e24 DpBoot.runtimeCode) : EngineReloc im :=
  ⟨CodeAt.sub hc 0 10 (by decide), CodeAt.sub hc 10 1 (by decide),
   CodeAt.sub hc 11 7 (by decide), CodeAt.sub hc 18 1 (by decide),
   CodeAt.sub hc 19 5 (by decide), CodeAt.sub hc 24 2 (by decide)⟩

/-- Relocated `Call` targeting `0x7e50` (`setRowCode`) instead of `0x5170`. -/
def CallR (code : List (BitVec 32)) (a : Word) (i w p k : Nat) :=
  ∃ u v z e f g,
    code[3*i]? = some u ∧ code[3*i+1]? = some v ∧ code[3*i+2]? = some z ∧
    decodeInstruction u = some (.base (.ADDI .x12 .x11 e)) ∧
    decodeInstruction v = some (.base (.ADDI .x10 .x0 f)) ∧
    decodeInstruction z = some (.base (.JAL .x1 g)) ∧
    signExtend12 e = -W (8*widthAt w p k) ∧ signExtend12 f = W (dpSpan w p (k+1)) ∧
    addr a (3*i+2) + signExtend21 g = 0x7e50 ∧
    ((addr a (3*i+2) + 4#64) &&& ~~~1#64) = addr a (3*(i+1))

theorem copy_start_r {im : Image} (hc : EngineReloc im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x7e70) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (aa : a%8=0) (lo : 8 ≤ a) (hi : a ≤ MEMORY_BYTES) :
    ∃ u, Steps im s 5 5 u ∧ u.pc = 0x7e24 ∧ u.getReg .x3 = 0x7e84 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x5 = s.getReg .x5 ∧ u.getReg .x6 = s.getReg .x6 ∧
      u.getReg .x7 = s.getReg .x7 ∧ u.getReg .x10 = s.getReg .x10 ∧
      DpBoot.ScanRegs u a (a-8) d n (u.getMem (W (a-8))) ∧ (∀ q, u.getMem q = s.getMem q) := by
  have e := negEight lo
  have valid : accessValid (W (a-8)) 8 = true := by
    apply accessValid_of_nat
    · rw [W, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]; omega
    · rw [W, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]; omega
  have st := symRun_sound setCopyBlockR hc.copy s hp (by
    simp only [setCopyBlockR.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha, e, valid])
  refine ⟨_, st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨ha, ?_, hd, hn, ?_⟩, fun _ => rfl⟩
  · change s.getReg .x8 + 0xfffffffffffffff8#64 = _; rw [ha, e]
  · change s.getMem (s.getReg .x8 + 0xfffffffffffffff8#64) = s.getMem (W (a-8)); rw [ha, e]

theorem transfer_r {im : Image} (hc : EngineReloc im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x7e70) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (lo : 8 ≤ a)
    (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES)
    (sep : a+8*n ≤ d ∨ d+8*n+8 ≤ a) :
    ∃ t, Steps im s (5+10*n+1+2) (5+10*n+1+2) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*n) ∧ t.getReg .x8 = W (a+8*n) ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x5 = s.getReg .x5 ∧
      t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d, d+8*n)] s t := by
  obtain ⟨u, su, up, u3, u1, u11, u5, u6, u7, u10, ur, um⟩ := copy_start_r hc hp ha hd hn aa lo (by omega)
  obtain ⟨v, uv, vp, vr, vd, va, vw, vm⟩ := copy_run hc.scan up ur pos lo aa ad na nd sep
  have ret := symRun_sound exitScanBlockR hc.exit v vp trivial
  have x3 := (vr .x3 (by decide)).trans u3
  have p : (exitScanBlockR.res.toState v).pc = 0x7e84 := by
    change v.getReg .x3 &&& ~~~1#64 = _
    rw [x3]; rfl
  have done := symRun_sound copyExitBlockR hc.done _ p trivial
  refine ⟨_, ((su.trans uv).trans ret).trans done, ?_, ?_, vd, va, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide), u1]
  · exact (vr .x11 (by decide)).trans u11
  · exact (vr .x10 (by decide)).trans u10
  · exact (vr .x5 (by decide)).trans u5
  · exact (vr .x6 (by decide)).trans u6
  · exact (vr .x7 (by decide)).trans u7
  · exact fun i hi => (vw i hi).trans (um _)
  · exact fun q hq => (vm q hq).trans (um q)

theorem row_start_r {im : Image} (hc : EngineReloc im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x7e50) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k)) :
    ∃ u, Steps im s 7 7 u ∧ u.pc = 0x7e24 ∧ u.getReg .x3 = 0x7e6c ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W (scratch (k+1)) ∧
      u.getReg .x5 = s.getReg .x5 ∧ u.getReg .x6 = s.getReg .x6 ∧
      u.getReg .x7 = s.getReg .x7 ∧
      DpBoot.ScanRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) 444 0 ∧
      (∀ q, u.getMem q = s.getMem q) := by
  have st := symRun_sound setRowBlockR hc.row s hp trivial
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha, next_scratch]
  exact ⟨_, st, rfl, rfl, rfl, rfl, rfl, e, rfl, rfl, rfl, ⟨ha, hb, e, rfl, rfl⟩, fun _ => rfl⟩

theorem evaluate_r {im : Image} (hc : EngineReloc im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x7e50) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 4448 4448 t ∧ t.pc = 0x7e6c ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = W (scratch (k+1)) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x7 = s.getReg .x7 ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1), scratch (k+1)+3552)] s t := by
  obtain ⟨u, su, up, u3, u1, u9, u10, u11, u5, u6, u7, ur, um⟩ := row_start_r hc hp ha hb
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  obtain ⟨v, uv, vp, vr, vw, vm⟩ := build_row hc.scan up ur hu pu hw lim hk
  have ret := symRun_sound exitScanBlockR hc.exit v vp trivial
  refine ⟨_, (su.trans uv).trans ret, ?_,
    (vr .x1 (by decide)).trans u1,
    (vr .x9 (by decide)).trans u9,
    (vr .x10 (by decide)).trans u10,
    (vr .x11 (by decide)).trans u11,
    (vr .x5 (by decide)).trans u5,
    (vr .x6 (by decide)).trans u6,
    (vr .x7 (by decide)).trans u7,
    fun i hi => vw i hi,
    fun q hq => (vm q hq).trans (um q)⟩
  change v.getReg .x3 &&& ~~~1#64 = _
  rw [vr .x3 (by decide), u3]; rfl

theorem emit_r {im : Image} (hc : EngineReloc im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x7e6c) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (9+10*dpSpan w p k) (9+10*dpSpan w p k) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x5 = s.getReg .x5 ∧
      t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x7 = s.getReg .x7 ∧
      DataAt (segment w p k) d t ∧
      MemEqOutside [(d, d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlockR hc.take s hp trivial
  let u := takeRowBlockR.res.toState s
  obtain ⟨hn1, _⟩ := DpBoot.spanBounds w p k
  obtain ⟨t, ut, tp, t11, t9, _, t10, t5, t6, t7, tw, tm⟩ := transfer_r hc (s := u) (a := scratch k)
    (n := dpSpan w p k) (d := d) rfl ha hd hn hn1 (by unfold scratch; omega)
    (by unfold scratch; omega) ad (by unfold scratch MEMORY_BYTES; omega)
    (by unfold MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))
  have run := load.trans ut
  change Steps im s (1+(5+10*dpSpan w p k+1+2)) (1+(5+10*dpSpan w p k+1+2)) t at run
  rw [show 1+(5+10*dpSpan w p k+1+2) = 9+10*dpSpan w p k by omega] at run
  refine ⟨t, run, tp, t11.trans ha, t9, t10, t5, t6, t7, ?_, fun q hq => tm q hq⟩
  exact emit_segment hw (fun i hi => (tw i hi).trans (h i (by omega)))

private theorem one_row_r {im : Image} (he : EngineReloc im) {a : Word} {code : List (BitVec 32)}
    {u : MachineState} {i w p k d : Nat}
    (hc : CodeAt im a code) (c : CallR code a i w p k) (up : u.pc = addr a (3*i))
    (r : u.getReg .x11 = W (scratch k)) (q : u.getReg .x9 = W d)
    (hu : CellRow u w p k) (hpad : Pad u) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p (k+1) ≤ 0xffcf70) :
    ∃ t, Steps im u (runCost w p k) (runCost w p k) t ∧
      t.pc = addr a (3*(i+1)) ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1), scratch (k+1)+3552), (d, d+8*dpSpan w p (k+1))] u t := by
  obtain ⟨u0, v0, z0, e, f, g, h0, h1, h2, d0, d1, d2, se, sf, sg, back⟩ := c
  let b := (u.setReg .x12 (u.getReg .x11 + signExtend12 e)).setPC (addr a (3*i+1))
  have sb : Steps im u 1 1 b :=
    Steps.step ((CodeAt.fetch_at hc (3*i) u0 h0 u up).trans d0)
      (by unfold b; rw [← addr_succ, ← up]; rfl) (Steps.refl _)
  let l := (b.setReg .x10 (b.getReg .x0 + signExtend12 f)).setPC (addr a (3*i+2))
  have bl : Steps im b 1 1 l :=
    Steps.step ((CodeAt.fetch_at hc (3*i+1) v0 h1 b rfl).trans d1)
      (by unfold l; rw [show addr a (3*i+2) = b.pc + 4#64 from (addr_succ a (3*i+1)).symm]; rfl)
      (Steps.refl _)
  have lt := Steps.of_jal_ra ((CodeAt.fetch_at hc (3*i+2) z0 h2 l rfl).trans d2)
  let j := (l.setReg .x1 (l.pc + 4#64)).setPC (l.pc + signExtend21 g)
  have j10 : j.getReg .x10 = W (dpSpan w p (k+1)) := by
    change 0#64 + signExtend12 f = _; rw [BitVec.zero_add, sf]
  have j11 : j.getReg .x11 = W (scratch k) := r
  have j12 : j.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change u.getReg .x11 + signExtend12 e = _
    rw [r, se, ← BitVec.sub_eq_add_neg]
    have wlim : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
    exact bv_ofNat_sub (by unfold scratch; omega) (by unfold scratch; omega)
  have jp : j.pc = 0x7e50 := sg
  obtain ⟨v, bv, vp, v1, v9, v10, v11, _, _, _, vr, vm⟩ :=
    evaluate_r he jp j11 j12 hu hpad hw lim hk
  obtain ⟨t, vt, tp, t11, t9, _, _, _, _, td, tm⟩ :=
    emit_r he vp v11 (v9.trans q) (v10.trans j10) vr hw hk ad dl du
  have tp' : t.pc = addr a (3*(i+1)) := by
    rw [tp, v1]; exact back
  rw [show runCost w p k = 3+4448+(9+10*dpSpan w p (k+1)) by unfold runCost; omega]
  refine ⟨t, Steps.of_eq (((sb.trans bl).trans lt).trans (bv.trans vt)) (by omega) (by omega),
    tp', t11, t9, ?_, ?_, td, ?_⟩
  · intro j hj
    rw [read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact vr j hj
  · intro j hj m hm hm'
    rw [read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact DpBoot.pad_write hpad vm j hj m hm hm'
  · intro q' hq'
    simp only [List.forall_mem_cons] at hq'
    exact (tm q' (by simpa using hq'.2)).trans (vm q' (by simpa using hq'.1))

private theorem extend_frame_r {s u t : MachineState} {lo n d len z : Nat}
    (f : MemEqOutside [(scratch (lo+1), scratch (lo+n)+3552), (d, d+len)] s u)
    (g : MemEqOutside [(scratch (lo+n+1), scratch (lo+n+1)+3552), (d+len, d+len+z)] u t) :
    MemEqOutside [(scratch (lo+1), scratch (lo+n+1)+3552), (d, d+(len+z))] s t := by
  intro x hx
  simp at hx
  have a : scratch (lo+1) ≤ scratch (lo+n+1) := by unfold scratch; omega
  have b : scratch (lo+n)+3552 ≤ scratch (lo+n+1)+3552 := by unfold scratch; omega
  refine (g x ?_).trans (f x ?_)
  · simp only [List.forall_mem_cons]
    refine ⟨hx.1.imp_left (fun h => lt_of_lt_of_le h a), ?_, by simp⟩
    rw [Nat.add_assoc]
    exact hx.2.imp_left (fun h => lt_of_lt_of_le h (Nat.le_add_right ..))
  · simp only [List.forall_mem_cons]
    refine ⟨hx.1.imp_right (fun h => le_trans b h), ?_, by simp⟩
    exact hx.2.imp_right (fun h => le_trans (Nat.add_le_add_left (Nat.le_add_right ..) d) h)

private theorem older_r {u t : MachineState} {j r d z w p : Nat}
    (f : MemEqOutside [(scratch r, scratch r+3552), (d, d+z)] u t)
    (h : CellRow u w p j) (hj : j < r) (hr : r ≤ 11) (hd : 0xff4a40 ≤ d) :
    CellRow t w p j := by
  intro i hi
  have := f (W (scratch j + 8*i))
  rw [this]
  · exact h i hi
  · rw [List.forall_mem_cons]
    simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch j + 8*i) (by unfold scratch; omega)]
    exact ⟨Or.inl (by unfold scratch; omega), Or.inl (by unfold scratch; omega), by simp⟩

private theorem rows_r {im : Image} (he : EngineReloc im) {a : Word} {code : List (BitVec 32)}
    {w p lo d : Nat} (n : Nat) {s : MachineState} (calls : ∀ i < n, CallR code a i w p (lo+i))
    (hc : CodeAt im a code) (hp : s.pc = a) (r : s.getReg .x11 = W (scratch lo))
    (q : s.getReg .x9 = W d) (h : CellRow s w p lo) (pad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo n).length ≤ 0xffcf70) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = addr a (3*n) ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x9 = W (d+(chunks w p lo n).length) ∧
      (∀ j, lo ≤ j → j ≤ lo+n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
      MemEqOutside [(scratch (lo+1), scratch (lo+n)+3552), (d, d+(chunks w p lo n).length)] s t := by
  induction n with
  | zero =>
    refine ⟨s, Steps.refl _, ?_, r, q, ?_, pad, ?_, fun _ _ => rfl⟩
    · change s.pc = a + 0#64; rw [hp, BitVec.add_zero]
    · intro j hj hj'; rw [show j = lo by omega]; exact h
    · intro i hi; change 8*i < 0 at hi; omega
  | succ n ih =>
    rw [chunks, List.length_append, DpBoot.segment_length hw] at du
    have al : (chunks w p lo n).length%8 = 0 := by have := chunks_size w p lo n; omega
    obtain ⟨u, su, up, ur, uq, uh, uz, ut, um⟩ :=
      ih (fun i hi => calls i (by omega)) (by omega) (by omega)
    obtain ⟨t, step, tp, tr, tq, th, tz, td, tm⟩ :=
      one_row_r he hc (calls n (by omega)) up ur uq (uh _ (by omega) le_rfl) uz hw lim (by omega)
        (by omega) (by omega) (by omega)
    have before : DataAt (chunks w p lo n) d t := by
      apply DpBoot.keep_data ut _ (by unfold MEMORY_BYTES; omega)
      intro x hx hx'
      apply tm; simp [scratch]; omega
    have b := joinData before td rfl al
    refine ⟨t, su.trans step, tp, tr, ?_, ?_, tz, b, ?_⟩
    · rw [chunks, List.length_append, DpBoot.segment_length hw, ← Nat.add_assoc]; exact tq
    · intro j hj hj'
      by_cases e : j = lo + n + 1
      · rwa [e]
      · exact older_r tm (uh j hj (by omega)) (by omega) (by omega) (by omega)
    · rw [chunks, List.length_append, DpBoot.segment_length hw]
      exact extend_frame_r um tm

private theorem rows_grp_r {im : Image} (he : EngineReloc im) {a : Word} {code : List (BitVec 32)}
    {w p lo d : Nat} (n : Nat) {s : MachineState} (calls : ∀ i < n, CallR code a i w p (lo+i))
    (hc : CodeAt im a code) (hp : s.pc = a) (r : s.getReg .x11 = W (scratch lo))
    (q : s.getReg .x9 = W d) (h : CellRow s w p lo) (pad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo n).length ≤ 0xffcf70) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = addr a (3*n) ∧ RowGrp w p lo n d s t := by
  obtain ⟨t, st, tp, _, t9, tc, tz, td, tm⟩ := rows_r he n calls hc hp r q h pad hw lim hk ad dl du
  exact ⟨t, st, tp, t9, tc, tz, td, tm⟩

private theorem bv_ne_r {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    W x = W y ↔ x = y := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [W, W, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at this
  · intro e; rw [e]

private theorem loopK_row_r {im : Image} (he : EngineReloc im) {a : Word} {u z : BitVec 32}
    {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepKCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x7e50)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {s : MachineState} {w p k d L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (k+1))) (h5 : s.getReg .x5 = W L)
    (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopKCost w p k) (loopKCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + 21 = L then addr a 4 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x10 = W (dpSpan w p (k+1) + 21) ∧ t.getReg .x5 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1), scratch (k+1)+3552), (d, d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨_, _⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b :=
    Steps.step ((CodeAt.fetch_at hc 0 u rfl s hp).trans du)
      (by unfold b; rw [← addr_succ, ← hp]; rfl) (Steps.refl _)
  have bl := Steps.of_jal_ra ((CodeAt.fetch_at hc 1 z rfl b rfl).trans dz)
  let l := (b.setReg .x1 (b.pc + 4#64)).setPC (b.pc + signExtend21 g)
  have l12 : l.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r, se, hwd, ← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch; omega) (by unfold scratch; omega)
  obtain ⟨m, lm, mp, m1, m9, m10, m11, m5, _, _, mh, mm⟩ :=
    evaluate_r he (s := l) (by change b.pc + signExtend21 g = 0x7e50; exact sg) r l12 h pad hw lim hk
  obtain ⟨t, mt, tp, t11, t9, t10, t5, _, _, td, tm⟩ :=
    emit_r he mp m11 (m9.trans q) (m10.trans hn) mh hw hk ad dl dh
  have tp' : t.pc = a + 8#64 := by rw [tp, m1]; exact back
  have sc : CodeAt im (a + 8#64) stepKCode := CodeAt.sub hc 2 2 (by simp [stepKCode])
  have run := symRun_reloc stepKBlock stepK_indep sc t tp' trivial
  let x := stepKBlock.res.st.toState t (stepKBlock.res.pc.eval t + ((a + 8#64) - 0x1000#64))
  have t10' : t.getReg .x10 = W (dpSpan w p (k+1)) := t10.trans (m10.trans hn)
  have t5' : t.getReg .x5 = W L := t5.trans (m5.trans h5)
  have sum : t.getReg .x10 + 21#64 = W (dpSpan w p (k+1) + 21) := by
    rw [t10', show (21#64 : BitVec 64) = W 21 from rfl, W, W, bv_ofNat_add]
  have cmp : (t.getReg .x10 + 21#64 = t.getReg .x5) ↔ dpSpan w p (k+1) + 21 = L := by
    rw [sum, t5', bv_ne_r (by omega) (by omega)]
  have xp : x.pc = if dpSpan w p (k+1) + 21 = L then addr a 4 else addr a 0 := by
    dsimp only [x, SymState.toState_pc]
    simp only [stepKBlock.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, cmp]
    split_ifs
    · exact bv_reloc_off a 8#64 4104#64 16#64 rfl
    · simp only [addr, BitVec.add_zero]; exact bv_reloc_off a 8#64 4088#64 0#64 rfl
  have xm : ∀ q', x.getMem q' = t.getMem q' := SymState.memEq_of_nil rfl t _
  have n2 : stepKBlock.res.steps = 2 := rfl
  have c2 : stepKBlock.res.cycles = 2 := rfl
  rw [n2, c2] at run
  have all := (((sb.trans bl).trans lm).trans mt).trans run
  refine ⟨x, Steps.of_eq all (by unfold loopKCost runCost; omega) (by unfold loopKCost runCost; omega),
    xp, t11, t9, sum, t5', ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [xm, read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact mh j hj
  · intro j hj m' hm hm'
    rw [xm, read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact DpBoot.pad_write pad mm j hj m' hm hm'
  · intro j hj; exact (xm _).trans (td j hj)
  · intro q' hq'
    simp only [List.forall_mem_cons] at hq'
    rw [xm]
    exact (tm q' (by simpa using hq'.2)).trans (mm q' (by simpa using hq'.1))

private theorem loop_row_r {im : Image} (he : EngineReloc im) {a : Word} {u z : BitVec 32}
    {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x7e50)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {s : MachineState} {w p k d v c L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (k+1))) (h6 : s.getReg .x6 = W v)
    (h7 : s.getReg .x7 = W c) (h5 : s.getReg .x5 = W L) (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70)
    (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopCost w p k) (loopCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + v = L then addr a 5 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x10 = W (dpSpan w p (k+1) + v) ∧ t.getReg .x6 = W (c - v) ∧
      t.getReg .x7 = W c ∧ t.getReg .x5 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1), scratch (k+1)+3552), (d, d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨_, _⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b :=
    Steps.step ((CodeAt.fetch_at hc 0 u rfl s hp).trans du)
      (by unfold b; rw [← addr_succ, ← hp]; rfl) (Steps.refl _)
  have bl := Steps.of_jal_ra ((CodeAt.fetch_at hc 1 z rfl b rfl).trans dz)
  let l := (b.setReg .x1 (b.pc + 4#64)).setPC (b.pc + signExtend21 g)
  have l12 : l.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r, se, hwd, ← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch; omega) (by unfold scratch; omega)
  obtain ⟨m, lm, mp, m1, m9, m10, m11, m5, m6, m7, mh, mm⟩ :=
    evaluate_r he (s := l) (by change b.pc + signExtend21 g = 0x7e50; exact sg) r l12 h pad hw lim hk
  obtain ⟨t, mt, tp, t11, t9, t10, t5, t6, t7, td, tm⟩ :=
    emit_r he mp m11 (m9.trans q) (m10.trans hn) mh hw hk ad dl dh
  have tp' : t.pc = a + 8#64 := by rw [tp, m1]; exact back
  have sc : CodeAt im (a + 8#64) stepCode := CodeAt.sub hc 2 3 (by simp [stepCode])
  have run := symRun_reloc stepBlock step_indep sc t tp' trivial
  let x := stepBlock.res.st.toState t (stepBlock.res.pc.eval t + ((a + 8#64) - 0x1000#64))
  have t10' : t.getReg .x10 = W (dpSpan w p (k+1)) := t10.trans (m10.trans hn)
  have t6' : t.getReg .x6 = W v := t6.trans (m6.trans h6)
  have t7' : t.getReg .x7 = W c := t7.trans (m7.trans h7)
  have t5' : t.getReg .x5 = W L := t5.trans (m5.trans h5)
  have sum : t.getReg .x10 + t.getReg .x6 = W (dpSpan w p (k+1) + v) := by
    rw [t10', t6', W, W, bv_ofNat_add]
  have diff : t.getReg .x7 - t.getReg .x6 = W (c - v) := by
    rw [t7', t6']; exact bv_ofNat_sub (by omega) (by omega)
  have cmp : (t.getReg .x10 + t.getReg .x6 = t.getReg .x5) ↔ dpSpan w p (k+1) + v = L := by
    rw [sum, t5', bv_ne_r (by omega) (by omega)]
  have xp : x.pc = if dpSpan w p (k+1) + v = L then addr a 5 else addr a 0 := by
    dsimp only [x, SymState.toState_pc]
    simp only [stepBlock.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, cmp]
    split_ifs
    · exact bv_reloc_off a 8#64 4108#64 20#64 rfl
    · simp only [addr, BitVec.add_zero]; exact bv_reloc_off a 8#64 4088#64 0#64 rfl
  have xm : ∀ q', x.getMem q' = t.getMem q' := SymState.memEq_of_nil rfl t _
  have n3 : stepBlock.res.steps = 3 := rfl
  have c3 : stepBlock.res.cycles = 3 := rfl
  rw [n3, c3] at run
  have all := (((sb.trans bl).trans lm).trans mt).trans run
  refine ⟨x, Steps.of_eq all (by unfold loopCost runCost; omega) (by unfold loopCost runCost; omega),
    xp, t11, t9, sum, diff, t7', t5', ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [xm, read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact mh j hj
  · intro j hj m' hm hm'
    rw [xm, read_away tm (by unfold scratch MEMORY_BYTES; omega) (.inl (by unfold scratch; omega))]
    exact DpBoot.pad_write pad mm j hj m' hm hm'
  · intro j hj; exact (xm _).trans (td j hj)
  · intro q' hq'
    simp only [List.forall_mem_cons] at hq'
    rw [xm]
    exact (tm q' (by simpa using hq'.2)).trans (mm q' (by simpa using hq'.1))

private theorem loopK_all_r {im : Image} (he : EngineReloc im) {a : Word} {u z : BitVec 32}
    {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepKCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x7e50)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + 21 = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + (n+1)) (groupCost w p lo (n+1) + (n+1)) t ∧
      t.pc = addr a 4 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  have cont : ∀ m, (∀ i < m, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L) →
      lo+m < 11 → d+(chunks w p lo m).length ≤ 0xffcf70 →
      ∃ t, Steps im s (groupCost w p lo m + m) (groupCost w p lo m + m) t ∧
        t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+m)) ∧
        t.getReg .x10 = W (dpSpan w p (lo+m+1)) ∧ t.getReg .x5 = W L ∧ RowGrp w p lo m d s t := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      refine ⟨s, Steps.refl _, hp, r, hn, h5, q, ?_, pad, ?_, fun _ _ => rfl⟩
      · intro j hj hj'; rw [show j = lo by omega]; exact h
      · intro i hi; change 8*i < 0 at hi; omega
    | succ m ih =>
      intro spm hkm dhm
      rw [chunks, List.length_append, DpBoot.segment_length hw] at dhm
      obtain ⟨u', su, up, ur, un, u5, uq, uh, uz, ut, um⟩ :=
        ih (fun i hi => spm i (by omega)) (by omega) (by omega)
      obtain ⟨sp1, sp2, sp3⟩ := spm m (by omega)
      obtain ⟨t, step, tp, tr, tq, t10, t5, th, tz, td, tm⟩ :=
        loopK_row_r he hc du dz se sg back (k := lo+m) up ur uq un u5 sp1
          (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have := chunks_len8 w p lo m; omega)
          (by omega) (by omega) Lb
      rw [sp2] at tp t10
      rw [if_neg sp3] at tp
      have jg : RowGrp w p (lo+m) 1 (d+(chunks w p lo m).length) u' t := by
        refine ⟨?_, ?_, tz, ?_, ?_⟩
        · rw [tq, chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]
        · intro j' hj hj'
          by_cases e' : j' = lo+m+1
          · rw [e']; exact th
          · rw [show j' = lo+m by omega]
            intro i hi
            have x : (W (scratch (lo+m) + 8*i)).toNat = scratch (lo+m) + 8*i :=
              bv_ofNat_toNat_of_lt (by unfold scratch; omega)
            rw [tm _ (by simp only [List.forall_mem_cons, x]; exact
              ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
            exact uh _ (by omega) le_rfl i hi
        · rw [chunks, chunks, List.nil_append, Nat.add_zero]; exact td
        · rw [chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]; exact tm
      have all := join_groups ⟨uq, uh, uz, ut, um⟩ jg (by omega) dl
        (by rw [chunks, List.length_append, DpBoot.segment_length hw]; omega)
      have gc : groupCost w p lo (m+1) = groupCost w p lo m + runCost w p (lo+m) := rfl
      refine ⟨t, Steps.of_eq (su.trans step) (by rw [gc]; unfold loopKCost; omega)
        (by rw [gc]; unfold loopKCost; omega), tp, ?_, ?_, t5, all⟩
      · rw [tr, show lo+(m+1) = lo+m+1 by omega]
      · rw [t10, show lo+(m+1)+1 = lo+m+2 by omega]
  rw [chunks, List.length_append, DpBoot.segment_length hw] at dh
  obtain ⟨sp1, sp2⟩ := last
  obtain ⟨u', su, up, ur, un, u5, uq, uh, uz, ut, um⟩ := cont n spans hk (by omega)
  obtain ⟨t, step, tp, tr, tq, _, _, th, tz, td, tm⟩ :=
    loopK_row_r he hc du dz se sg back (k := lo+n) up ur uq un u5 sp1
      (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega)
      (by omega) (by omega) Lb
  rw [if_pos sp2] at tp
  have jg : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_, ?_, tz, ?_, ?_⟩
    · rw [tq, chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]
    · intro j' hj hj'
      by_cases e' : j' = lo+n+1
      · rw [e']; exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
          bv_ofNat_toNat_of_lt (by unfold scratch; omega)
        rw [tm _ (by simp only [List.forall_mem_cons, x]; exact
          ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks, chunks, List.nil_append, Nat.add_zero]; exact td
    · rw [chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]; exact tm
  have all := join_groups ⟨uq, uh, uz, ut, um⟩ jg (by omega) dl
    (by rw [chunks, List.length_append, DpBoot.segment_length hw]; omega)
  have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
  refine ⟨t, Steps.of_eq (su.trans step) (by rw [gc]; unfold loopKCost; omega)
    (by rw [gc]; unfold loopKCost; omega), tp, ?_, all⟩
  rw [tr, show lo+(n+1) = lo+n+1 by omega]

private theorem loop_all_r {im : Image} (he : EngineReloc im) {a : Word} {u z : BitVec 32}
    {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x7e50)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d v c L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + tog v c n = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h6 : s.getReg .x6 = W v)
    (h7 : s.getReg .x7 = W c) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + 2*(n+1)) (groupCost w p lo (n+1) + 2*(n+1)) t ∧
      t.pc = addr a 5 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  have cont : ∀ m, (∀ i < m, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L) →
      lo+m < 11 → d+(chunks w p lo m).length ≤ 0xffcf70 →
      ∃ t, Steps im s (groupCost w p lo m + 2*m) (groupCost w p lo m + 2*m) t ∧
        t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+m)) ∧
        t.getReg .x10 = W (dpSpan w p (lo+m+1)) ∧ t.getReg .x6 = W (tog v c m) ∧
        t.getReg .x7 = W c ∧ t.getReg .x5 = W L ∧ RowGrp w p lo m d s t := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      refine ⟨s, Steps.refl _, hp, r, hn, h6, h7, h5, q, ?_, pad, ?_, fun _ _ => rfl⟩
      · intro j hj hj'; rw [show j = lo by omega]; exact h
      · intro i hi; change 8*i < 0 at hi; omega
    | succ m ih =>
      intro spm hkm dhm
      rw [chunks, List.length_append, DpBoot.segment_length hw] at dhm
      obtain ⟨u', su, up, ur, un, u6, u7, u5, uq, uh, uz, ut, um⟩ :=
        ih (fun i hi => spm i (by omega)) (by omega) (by omega)
      obtain ⟨sp1, sp2, sp3⟩ := spm m (by omega)
      obtain ⟨t, step, tp, tr, tq, t10, t6, t7, t5, th, tz, td, tm⟩ :=
        loop_row_r he hc du dz se sg back (k := lo+m) up ur uq un u6 u7 u5 sp1
          (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have := chunks_len8 w p lo m; omega)
          (by omega) (by omega) (tog_le vc m) cb Lb
      rw [sp2] at tp t10
      rw [if_neg sp3] at tp
      have jg : RowGrp w p (lo+m) 1 (d+(chunks w p lo m).length) u' t := by
        refine ⟨?_, ?_, tz, ?_, ?_⟩
        · rw [tq, chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]
        · intro j' hj hj'
          by_cases e' : j' = lo+m+1
          · rw [e']; exact th
          · rw [show j' = lo+m by omega]
            intro i hi
            have x : (W (scratch (lo+m) + 8*i)).toNat = scratch (lo+m) + 8*i :=
              bv_ofNat_toNat_of_lt (by unfold scratch; omega)
            rw [tm _ (by simp only [List.forall_mem_cons, x]; exact
              ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
            exact uh _ (by omega) le_rfl i hi
        · rw [chunks, chunks, List.nil_append, Nat.add_zero]; exact td
        · rw [chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]; exact tm
      have all := join_groups ⟨uq, uh, uz, ut, um⟩ jg (by omega) dl
        (by rw [chunks, List.length_append, DpBoot.segment_length hw]; omega)
      have gc : groupCost w p lo (m+1) = groupCost w p lo m + runCost w p (lo+m) := rfl
      refine ⟨t, Steps.of_eq (su.trans step) (by rw [gc]; unfold loopCost; omega)
        (by rw [gc]; unfold loopCost; omega), tp, ?_, ?_, ?_, t7, t5, all⟩
      · rw [tr, show lo+(m+1) = lo+m+1 by omega]
      · rw [t10, show lo+(m+1)+1 = lo+m+2 by omega]
      · rw [t6, ← tog_succ vc m]
  rw [chunks, List.length_append, DpBoot.segment_length hw] at dh
  obtain ⟨sp1, sp2⟩ := last
  obtain ⟨u', su, up, ur, un, u6, u7, u5, uq, uh, uz, ut, um⟩ := cont n spans hk (by omega)
  obtain ⟨t, step, tp, tr, tq, _, _, _, _, th, tz, td, tm⟩ :=
    loop_row_r he hc du dz se sg back (k := lo+n) up ur uq un u6 u7 u5 sp1
      (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega)
      (by omega) (by omega) (tog_le vc n) cb Lb
  rw [if_pos sp2] at tp
  have jg : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_, ?_, tz, ?_, ?_⟩
    · rw [tq, chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]
    · intro j' hj hj'
      by_cases e' : j' = lo+n+1
      · rw [e']; exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
          bv_ofNat_toNat_of_lt (by unfold scratch; omega)
        rw [tm _ (by simp only [List.forall_mem_cons, x]; exact
          ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks, chunks, List.nil_append, Nat.add_zero]; exact td
    · rw [chunks, chunks, List.nil_append, DpBoot.segment_length hw, Nat.add_zero]; exact tm
  have all := join_groups ⟨uq, uh, uz, ut, um⟩ jg (by omega) dl
    (by rw [chunks, List.length_append, DpBoot.segment_length hw]; omega)
  have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
  refine ⟨t, Steps.of_eq (su.trans step) (by rw [gc]; unfold loopCost; omega)
    (by rw [gc]; unfold loopCost; omega), tp, ?_, all⟩
  rw [tr, show lo+(n+1) = lo+n+1 by omega]

private theorem table_body_r {im : Image} {s : MachineState} {w p d n G : Nat} {a P : Word}
    (he : EngineReloc im) (hp : s.pc = 0x7e6c) (ret : s.getReg .x1 &&& ~~~1#64 = a)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W 1) (b : CellRow s w p 0) (pad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+8+n ≤ 0xffcf70) (len : (chunks w p 0 11).length = n)
    (body : ∀ u : MachineState, u.pc = a → u.getReg .x11 = W (scratch 0) →
      u.getReg .x9 = W (d+8) → CellRow u w p 0 → Pad u →
      ∃ t, Steps im u G G t ∧ t.pc = P ∧ RowGrp w p 0 11 (d+8) u t) :
    ∃ t, Steps im s (19+G) (19+G) t ∧
      t.pc = P ∧ t.getReg .x9 = W (d+8+n) ∧ Pad t ∧
      CellRow t w p 9 ∧ DataAt (dpPack w p (widths w p 11)) d t ∧ Work d (d+8+n) s t := by
  obtain ⟨u, su, up, u11, u9, _, _, _, _, ud, um⟩ := emit_r he hp ha hd (by rw [wp_zero]; exact hn)
    b hw (by decide) ad dl (by rw [wp_zero]; omega)
  rw [wp_zero] at su u9 um
  have ub : CellRow u w p 0 := fun i hi =>
    (read_away um (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))).trans (b i hi)
  have uz : Pad u := fun j hj i hi hi' =>
    (read_away um (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))).trans (pad j hj i hi hi')
  obtain ⟨t, ut, tp, t9, tr, tz, td, tm⟩ := body u (up.trans ret) u11 (by rw [u9]) ub uz
  rw [len] at t9 tm
  have work : Work (d+8) (d+8+n) u t := tm
  have sz : (segment w p 0).length = 8 := by rw [DpBoot.segment_length hw, wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
  refine ⟨t, su.trans ut, tp, t9, tz, tr 9 (by decide) (by decide), ?_, work.initial um (by omega)⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])

private theorem loopAR_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0xf99ff0ef#32 = some (.base (.JAL .x1 2097048#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ addr 0x7eb4 1 + signExtend21 2097048#21 = 0x7e50 ∧
    ((addr 0x7eb4 1 + 4#64) &&& ~~~1#64) = addr 0x7eb4 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem lastAR_calls : ∀ i < 1, CallR lastAReloc 0x7ec4 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xf85ff0ef#32, 3752#12, 399#12, 2097028#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tailBR_calls : ∀ i < 2, CallR tailBReloc 0x7ed8 i 43 9 (9+i) := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf71ff0ef#32, 3760#12, 210#12, 2097008#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf65ff0ef#32, 3760#12, 399#12, 2096996#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem loopCR_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0xf3dff0ef#32 = some (.base (.JAL .x1 2096956#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ addr 0x7f10 1 + signExtend21 2096956#21 = 0x7e50 ∧
    ((addr 0x7f10 1 + 4#64) &&& ~~~1#64) = addr 0x7f10 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem lastCR_calls : ∀ i < 2, CallR lastCReloc 0x7f24 i 54 10 (9+i) := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf25ff0ef#32, 3664#12, 444#12, 2096932#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xf19ff0ef#32, 3672#12, 444#12, 2096920#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure ScheduleR (im : Image) : Prop where
  engine : EngineReloc im
  seedA : CodeAt im 0x7ea4 seedAReloc
  setA : CodeAt im 0x7eac setAReloc
  loopA : CodeAt im 0x7eb4 loopAReloc
  lastA : CodeAt im 0x7ec4 lastAReloc
  resumeB : CodeAt im 0x7ed0 resumeBReloc
  tailB : CodeAt im 0x7ed8 tailBReloc
  resumeC : CodeAt im 0x7ef0 resumeCReloc
  seedC : CodeAt im 0x7ef8 seedCReloc
  setC : CodeAt im 0x7f00 setCReloc
  loopC : CodeAt im 0x7f10 loopCReloc
  lastC : CodeAt im 0x7f24 lastCReloc

private theorem scheduleR {im : Image} (hrt : CodeAt im 0x7e24 DpBoot.runtimeCode)
    (hsched : CodeAt im 0x7e8c dpSchedReloc) : ScheduleR im :=
  ⟨engineReloc hrt,
   CodeAt.sub hsched 6 2 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 8 2 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 10 4 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 14 3 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 17 2 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 19 6 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 25 2 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 27 2 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 29 4 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 33 5 (by rw [dpSchedReloc_len]; omega),
   CodeAt.sub hsched 38 6 (by rw [dpSchedReloc_len])⟩

/-- Relocated width 43 rows 0..10 after the seed: loop registers, ten looped rows, row 10. -/
private theorem plain_body_r {im : Image} (h : ScheduleR im) {u : MachineState} (up : u.pc = 0x7eac)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff4a40+8))
    (uc : CellRow u 43 11 0) (uz : Pad u) :
    ∃ t, Steps im u 64712 64712 t ∧ t.pc = 0x7ed0 ∧ RowGrp 43 11 0 11 (0xff4a40+8) u t := by
  have sv := symRun_sound setABlockR h.setA u up trivial
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := loopAR_head
  obtain ⟨t, vt, tp, t11, g1⟩ :=
    loopK_all_r (s := setABlockR.res.toState u) h.engine h.loopA hd0 hd1 hd2 hd3 hd4
      (lo := 0) (d := 0xff4a40+8) (L := 232) 9 loopA_spans loopA_last rfl u11 u9
      rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [chunks_len_eq]; decide) (by decide)
  obtain ⟨x, tx, xp, g2⟩ :=
    rows_grp_r (s := t) h.engine (lo := 10)
      (d := 0xff4a40+8+(chunks 43 11 0 (9+1)).length) 1 lastAR_calls h.lastA (by rw [tp]; rfl) t11 g1.1
      (g1.2.1 10 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
      (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
      (by rw [chunks_len_eq, chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n2 : setABlockR.res.steps = 2 := rfl
  have c2 : setABlockR.res.cycles = 2 := rfl
  rw [n2, c2] at sv
  have xp' : x.pc = 0x7ed0 := by rw [xp]; decide
  have e11 : 9+1+1 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 43 11 0 11 (0xff4a40+8) u x := all
  exact ⟨x, Steps.of_eq ((sv.trans vt).trans tx) plain_cycles plain_cycles, xp', all'⟩

private theorem plain_run_r {im : Image} {s : MachineState} (h : ScheduleR im) (hp : s.pc = 0x7ea4)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) :
    ∃ t, Steps im s 64733 64733 t ∧ t.pc = 0x7ed0 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      CellRow t 43 9 9 ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧ Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlockR h.seedA s hp trivial
  obtain ⟨t, ut, tp, t9, tz, tr, td, tm⟩ :=
    table_body_r (s := seedABlockR.res.toState s) (G := 64712)
      h.engine rfl (by rw [show (seedABlockR.res.toState s).getReg .x1 = 0x7eac#64 from rfl]; rfl)
      ha hd rfl z pad (by decide) (by decide) (by decide) (by decide) (by decide)
      DpBoot.plain_length (fun _ up u11 u9 uc uz => plain_body_r h up u11 u9 uc uz)
  exact ⟨t, su.trans ut, tp, t9, tz, tr, td, tm⟩

private theorem middle_run_r {im : Image} {s : MachineState} (h : ScheduleR im) (hp : s.pc = 0x7ed0)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s) :
    ∃ t, Steps im s 15012 15012 t ∧ t.pc = 0x7ef0 ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t := by
  have su := symRun_sound resumeBBlockR h.resumeB s hp trivial
  obtain ⟨t, ut, tp, _, t9, _, tz, td, tm⟩ :=
    rows_r (s := resumeBBlockR.res.toState s)
      h.engine 2 tailBR_calls h.tailB rfl rfl hd z pad (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [tailB_length]; decide)
  rw [tailB_cycles] at ut
  rw [tailB_length] at t9 tm
  rw [tail_start]
  refine ⟨t, su.trans ut, tp, t9, tz, td, ?_⟩
  intro x hx
  apply tm
  simp [scratch] at hx ⊢
  omega

/-- Relocated width 54 rows 0..10 after the seed: loop registers, nine looped rows, rows 9 and 10. -/
private theorem broad_body_r {im : Image} (h : ScheduleR im) {u : MachineState} (up : u.pc = 0x7f00)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff8e30+8))
    (uc : CellRow u 54 10 0) (uz : Pad u) :
    ∃ t, Steps im u 69952 69952 t ∧ t.pc = 0x7f3c ∧ RowGrp 54 10 0 11 (0xff8e30+8) u t := by
  have sv := symRun_sound setCBlockR h.setC u up trivial
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := loopCR_head
  obtain ⟨t, vt, tp, t11, g1⟩ :=
    loop_all_r (s := setCBlockR.res.toState u) h.engine h.loopC hd0 hd1 hd2 hd3 hd4
      (lo := 0) (d := 0xff8e30+8) (v := 27) (c := 53) (L := 266) 8 loopC_spans loopC_last
      rfl u11 u9 rfl rfl rfl rfl uc uz (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [chunks_len_eq]; decide) (by decide) (by decide) (by decide)
  obtain ⟨x, tx, xp, g2⟩ :=
    rows_grp_r (s := t) h.engine (lo := 9)
      (d := 0xff8e30+8+(chunks 54 10 0 (8+1)).length) 2 lastCR_calls h.lastC (by rw [tp]; rfl) t11 g1.1
      (g1.2.1 9 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
      (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
      (by rw [chunks_len_eq, chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n4 : setCBlockR.res.steps = 4 := rfl
  have c4 : setCBlockR.res.cycles = 4 := rfl
  rw [n4, c4] at sv
  have xp' : x.pc = 0x7f3c := by rw [xp]; decide
  have e11 : 8+1+2 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 54 10 0 11 (0xff8e30+8) u x := all
  exact ⟨x, Steps.of_eq ((sv.trans vt).trans tx) broad_cycles broad_cycles, xp', all'⟩

private theorem broad_run_r {im : Image} {s : MachineState} (h : ScheduleR im) (hp : s.pc = 0x7ef0)
    (hd : s.getReg .x9 = W 0xff8e30) (z : CellRow s 54 10 0) (pad : Pad s) :
    ∃ t, Steps im s 69975 69975 t ∧ t.pc = 0x7f3c ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlockR h.resumeC s hp trivial
  let b := resumeCBlockR.res.toState s
  have bu := symRun_sound seedCBlockR h.seedC b rfl trivial
  obtain ⟨t, ut, tp, t9, _, _, td, tm⟩ :=
    table_body_r (s := seedCBlockR.res.toState b) (G := 69952)
      h.engine rfl (by rw [show (seedCBlockR.res.toState b).getReg .x1 = 0x7f00#64 from rfl]; rfl)
      rfl hd rfl z pad (by decide) (by decide) (by decide) (by decide) (by decide)
      DpBoot.broad_length (fun _ up u11 u9 uc uz => broad_body_r h up u11 u9 uc uz)
  exact ⟨t, (sb.trans bu).trans ut, tp, t9, td, tm⟩

/-- Relocated `DpBoot.tables_run` at `pc = 0x7ea4` (after `contReloc` at `0x7e8c`).
Generates all `34,096 B` of `DpBoot.tables` at `0xff4a40..0xffcf70` in `149,720` steps/cycles,
leaving `pc = 0x7f3c` (entry to `RankBoot.sgCode`). Zero `sorry`. -/
theorem tables_run_reloc_spec {im : Image} {s : MachineState}
    (hrt : CodeAt im 0x7e24 DpBoot.runtimeCode)
    (hsched : CodeAt im 0x7e8c dpSchedReloc)
    (hp : s.pc = 0x7ea4)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) :
    ∃ t, Steps im s 149720 149720 t ∧ t.pc = 0x7f3c ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  have h : ScheduleR im := scheduleR hrt hsched
  obtain ⟨u, su, up, u9, uz, ur, ud, um⟩ := plain_run_r h hp ha hd (z 43 11) pad
  obtain ⟨v, uv, vp, v9, vz, vd, vm⟩ := middle_run_r h up u9 ur uz
  have x := um.link vm (by decide) (by decide)
  obtain ⟨t, vt, tp, _, td, tm⟩ := broad_run_r h vp v9 (x.base (z 54 10) (by decide)) vz
  have y := vm.link tm (by decide) (by decide)
  have dl := y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  refine ⟨t, (su.trans uv).trans vt, tp, ?_, x.link tm (by decide) (by decide)⟩
  exact joinData both td (by rw [List.length_append, plain_bytes, middle_bytes])
    (by rw [List.length_append, plain_bytes, middle_bytes])

end RelocDp

/-! ### Sign boot block (220 words = 880 B, appended at 0x7dc8, entry at 0x7de0) -/

def signBootBase : Nat := 0x7dc8
def signBootEntry : Nat := 0x7de0
def signEntryJal : BitVec 32 := 0x5e10606f#32

def signPre : List (BitVec 32) := [
  0x00010413#32, 0x00fd04b7#32, 0x00fff537#32, 0x63050513#32,
  0xfd9ff0ef#32, 0x00ff44b7#32, 0xc9048493#32, 0x1b640513#32]

def signJumpRt : List (BitVec 32) := [0x06c0006f#32]

def signPost : List (BitVec 32) := [
  0x00fd0437#32, 0x00fea4b7#32, 0xcc048493#32, 0x00fda537#32, 0xfd050513#32,
  0xca5ff0ef#32, 0x00fea137#32, 0xcc010113#32, 0xfe013c23#32, 0xcd0f906f#32]

def signBootCode : List (BitVec 32) :=
  copyHelper ++ signPre ++ FoldStream.bodyCode ++ signJumpRt ++
  DpBoot.runtimeCode ++ dpSchedReloc ++ RankBoot.sgCode ++ signPost

theorem signBootCode_len : signBootCode.length = 220 := by
  simp only [signBootCode, List.length_append, copyHelper_len,
    show signPre.length = 8 from rfl,
    show FoldStream.bodyCode.length = 8 from rfl,
    show signJumpRt.length = 1 from rfl,
    DpBoot.runtime_length, dpSchedReloc_len, RankBoot.sgCode_len,
    show signPost.length = 10 from rfl]

def signCompactData : List Byte := FoldStream.src ++ RankBoot.sgCompact

theorem signCompactData_len : signCompactData.length = 2512 := by
  rw [signCompactData, List.length_append, FoldStream.src_len, RankBoot.sgCompact_len]

theorem signEntryJal_decode :
    decodeInstruction signEntryJal = some (.base (.JAL .x0 28128#21)) := rfl

theorem signEntryJal_target :
    (0x1000#64 : Word) + signExtend21 28128#21 = W signBootEntry := rfl

/-! ### Verify boot block (149 words = 596 B, appended at 0x34d4, entry at 0x34ec) -/

def verifyBootBase : Nat := 0x34d4
def verifyBootEntry : Nat := 0x34ec
def verifyEntryJal : BitVec 32 := 0x4ec0206f#32

def verifyPre : List (BitVec 32) := [
  0x00010413#32, 0x00fea4b7#32, 0xcc048493#32, 0x00ff7537#32, 0x10050513#32,
  0xfd5ff0ef#32, 0x00ff54b7#32, 0xa4048493#32, 0x00fff537#32, 0x63050513#32,
  0xfc1ff0ef#32, 0x00ff44b7#32, 0xc9048493#32, 0x1b640513#32]

def verifyPost : List (BitVec 32) := [
  0x00fa0137#32, 0x000010b7#32, 0x00408093#32, 0xaedfe06f#32]

def verifyBootCode : List (BitVec 32) :=
  copyHelper ++ verifyPre ++ FoldStream.bodyCode ++ RankBoot.sgCode ++ verifyPost

theorem verifyBootCode_len : verifyBootCode.length = 149 := by
  simp only [verifyBootCode, List.length_append, copyHelper_len,
    show verifyPre.length = 14 from rfl,
    show FoldStream.bodyCode.length = 8 from rfl,
    RankBoot.sgCode_len,
    show verifyPost.length = 4 from rfl]

def verifyCompactDisk : List Byte :=
  PairedDisk.pool ++ DpBoot.tables ++ FoldStream.src ++ RankBoot.sgCompact

theorem verifyCompactDisk_len : verifyCompactDisk.length = 72624 := by
  simp only [verifyCompactDisk, List.length_append, PairedDisk.pool_len,
    DpBoot.table_bytes, FoldStream.src_len, RankBoot.sgCompact_len]

theorem verifyEntryJal_decode :
    decodeInstruction verifyEntryJal = some (.base (.JAL .x0 9452#21)) := rfl

theorem verifyEntryJal_target :
    (0x1000#64 : Word) + signExtend21 9452#21 = W verifyBootEntry := rfl

shrincs_block signPreCall1 := symRun {} (signPre.take 5) 0x7de0#64 6
shrincs_block signPreFold := symRun {} (signPre.drop 5) 0x7df4#64 4
shrincs_block signJumpRtBlock := symRun {} signJumpRt 0x7e20#64 2
shrincs_block signPostCall2 := symRun {} (signPost.take 6) 0x8110#64 7
shrincs_block signPostExit := symRun {} (signPost.drop 6) 0x8128#64 5

shrincs_block verifyPreCall1 := symRun {} (verifyPre.take 6) 0x34ec#64 7
shrincs_block verifyPreCall2 := symRun {} ((verifyPre.drop 6).take 5) 0x3504#64 6
shrincs_block verifyPreFold := symRun {} (verifyPre.drop 11) 0x3518#64 4
shrincs_block verifyPostBlock := symRun {} verifyPost 0x3718#64 5

/-! ### Exact cycle accounting -/

/-- Exact verify boot cycles:
    copy pool (4,502 * 5 = 22,510) + copy tables (4,262 * 5 = 21,310) +
    FoldStream.run (3,504) + RankBoot.sg_install (24,367) + trampoline (21) = 71,712. -/
abbrev verifyBootCycles : Nat := 71712

/-- Exact sign boot cycles:
    copy1 (5,114 * 5 = 25,570) + FoldStream.run (3,504) + DpBoot.tables_run (149,726) +
    RankBoot.sg_install (24,367) + copy2 (5,114 * 5 = 25,570) + trampoline (27) = 228,764. -/
abbrev signBootCycles : Nat := 228764

theorem verify_boot_fits :
    ORACLE_QUERY_RISCV_CYCLES * 2258 + (151028 + verifyBootCycles) ≤ 550600 := by decide

theorem wave_byte_sum :
    7340 + (28984 + 43424) + (10024 + 72624) = 162396 := rfl

end ShrincsGolfCandidate.S2769.Machine.DpWaveBoot
