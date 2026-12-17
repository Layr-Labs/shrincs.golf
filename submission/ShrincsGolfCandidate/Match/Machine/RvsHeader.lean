-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): each header chunk only loads its two halves; the scan routine combines them, so the header is 80 words shorter and the packer starts at 0x72f4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. The exact bound follows by rewriting. Use the compact read-only data layout. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-!
# Final header preparation and packing handoff (`RvsHeader.lean`)

Placed at `0x6d1c` (278 RV64IM instructions, exactly the size of the linked slot).
Performs:
1. Salt restoration from spill slots `0x1a000..0x1a008` into `ADDR_R97` (`0x1060..0x1068`).
2. Top-sibling stripping from slot 36 (`mnodeA 36 = 0x3520`) by `2^19 * 5 * 111237`
   into `ADDR_CARRY` (`0x1090..0x1098`).
3. In-place rank-to-plainNo conversion of `ADDR_BGS_RK` (`0x1500..0x1578`, 15 words)
   so that `Survive.DigMem` becomes `Machine.DigestInMem` for `PackSpec`.
4. Stack setup (`sp = 0xfa0000`), absolute call to `pack` at `0x7174`, and a
   success `HALT` continuation (`t0 = 1`, `a0 = 0`, `ecall`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace RvsHeaderP

/-! ============================================================================
    SECTION 1: Pure Weight-Table Scanning Math (`plainNo`)
    ============================================================================ -/

/-- Unpack 12 5-bit weights from a 60-bit natural number. -/
def unpack12 (v : Nat) : List Nat :=
  (List.range 12).map fun j => (v / 2 ^ (5 * j)) % 32

/-- Unpack `n` 5-bit weights from `v`. -/
def unpackN (n v : Nat) : List Nat :=
  (List.range n).map fun j => (v / 2 ^ (5 * j)) % 32

/-- One branchless step of the prefix-sum rank scanner. -/
def scanStep (st : Nat × Nat × Bool) (wt : Nat) : Nat × Nat × Bool :=
  if st.2.2 && wt ≤ st.1 then (st.1 - wt, st.2.1 + 1, true) else (st.1, st.2.1, false)

theorem foldl_scanStep_false (ws : List Nat) (rem i : Nat) :
    ws.foldl scanStep (rem, i, false) = (rem, i, false) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [scanStep] using ih

theorem rankIndices_cons (w : Nat) (ws : List Nat) :
    CodeW.Dig.rankIndices (ws.length + 1) (w :: ws) =
      List.replicate w 0 ++ (CodeW.Dig.rankIndices ws.length ws).map (· + 1) := by
  unfold CodeW.Dig.rankIndices
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun j _ => ?_
  simp [List.map_replicate]

theorem rankIndices_length (wt : List Nat) :
    (CodeW.Dig.rankIndices wt.length wt).length = wt.sum := by
  induction wt with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, rankIndices_cons, List.length_append, List.length_replicate,
      List.length_map, ih, List.sum_cons]

theorem foldl_scanStep_rankIndices (wt : List Nat) (i k : Nat) (hk : k < wt.sum) :
    (wt.foldl scanStep (k, i, true)).2.1 =
      i + (CodeW.Dig.rankIndices wt.length wt).getD k 0 ∧
    (wt.foldl scanStep (k, i, true)).2.2 = false := by
  induction wt generalizing i k with
  | nil => simp at hk
  | cons w ws ih =>
    simp only [List.sum_cons] at hk
    rw [List.foldl_cons, List.length_cons, rankIndices_cons]
    by_cases hkw : k < w
    · have hnot : ¬ (w ≤ k) := by omega
      simp only [scanStep, Bool.true_and, decide_eq_true_eq, hnot, ↓reduceIte, foldl_scanStep_false]
      have hget : (List.replicate w 0 ++ (CodeW.Dig.rankIndices ws.length ws).map (· + 1)).getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, if_pos hkw]
        rfl
      rw [hget]
      exact ⟨by omega, trivial⟩
    · have hwk : w ≤ k := by omega
      simp only [scanStep, Bool.true_and, decide_eq_true_eq, hwk, ↓reduceIte]
      have hsub : k - w < ws.sum := by omega
      obtain ⟨hidx, hact⟩ := ih (i + 1) (k - w) hsub
      have hlen : k - w < (CodeW.Dig.rankIndices ws.length ws).length := by
        rw [rankIndices_length]; exact hsub
      have hget : (List.replicate w 0 ++ (CodeW.Dig.rankIndices ws.length ws).map (· + 1)).getD k 0 =
          (CodeW.Dig.rankIndices ws.length ws).getD (k - w) 0 + 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.length_replicate, List.getElem?_map,
          List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      rw [hget, hidx]
      exact ⟨by omega, hact⟩

theorem foldl_scanStep_padded (wt zs : List Nat) (k : Nat) (hk : k < wt.sum) :
    ((wt ++ zs).foldl scanStep (k, 0, true)).2.1 =
      (CodeW.Dig.rankIndices wt.length wt).getD k 0 := by
  rw [List.foldl_append]
  obtain ⟨hidx, hact⟩ := foldl_scanStep_rankIndices wt 0 k hk
  rcases hst : wt.foldl scanStep (k, 0, true) with ⟨rem, idx, act⟩
  rw [hst] at hidx hact
  dsimp only at hidx hact
  subst hact
  rw [foldl_scanStep_false]
  dsimp only
  omega

/-- Packed 60-bit chunks (12 × 5-bit weights per word) for the four `plainNo` tables. -/
def chunks0 : List Nat := [
  0x195545146319958, 0x31464214e929062, 0x294842148421085, 0x20c642a4e531485,
  0x088840884219906, 0x104221842118c21, 0x214842908428c42, 0x1082108c4208864,
  0x20c2418c4110801, 0x104221882210c64, 0x104631808318843, 0x0000420c6318c63
]

def chunks1 : List Nat := [
  0x1084518c4229063, 0x10c851884219483, 0x2908420c6321063, 0x2146318c6520c63,
  0x20c6210c8418843, 0x1908418c6418843, 0x2106210c8520c63, 0x10c621086310843,
  0x18c6318c6318c62, 0x1884218c4210c84, 0x190621884310843, 0x1086210c6318c63,
  0x10c6318c4210842, 0x18c421086310c63, 0x000001086218c43
]

def chunksM : List Nat := [
  0x398a529d0629084, 0x214c7394a5298e9, 0x294a521085314a4, 0x001ce6318a5294a4
]

def chunks14 : List Nat := [
  0x108421084218c64, 0x108421086318c81, 0x1084210c6318c42, 0x1084218c6318842,
  0x1084210c6310842, 0x108421084218842, 0x108421082310842, 0x108420846210842,
  0x108420842210842, 0x108421042100842
]

theorem chunks0_eq : chunks0.flatMap unpack12 = CodeW.wt0 ++ [0, 0, 0] := by decide +kernel
theorem chunks1_eq : chunks1.flatMap unpack12 = CodeW.wt1 ++ [0, 0, 0, 0] := by decide +kernel
theorem chunksM_eq : chunksM.flatMap unpack12 = CodeW.wtM ++ [0] := by decide +kernel
theorem chunks14_eq : chunks14.flatMap unpack12 = CodeW.wt14 ++ [] := by decide +kernel

theorem chunks0_lt : ∀ v ∈ chunks0, v < 2 ^ 60 := by decide
theorem chunks1_lt : ∀ v ∈ chunks1, v < 2 ^ 60 := by decide
theorem chunksM_lt : ∀ v ∈ chunksM, v < 2 ^ 60 := by decide
theorem chunks14_lt : ∀ v ∈ chunks14, v < 2 ^ 60 := by decide

theorem wt_meta :
    CodeW.wt0.length = 141 ∧ CodeW.wt0.sum = 512 ∧
    CodeW.wt1.length = 176 ∧ CodeW.wt1.sum = 512 ∧
    CodeW.wtM.length = 47 ∧ CodeW.wtM.sum = 255 ∧
    CodeW.wt14.length = 120 ∧ CodeW.wt14.sum = 255 := by decide +kernel

theorem plainNo_eq_chunks0 (k : Nat) (hk : k < 512) :
    ((chunks0.flatMap unpack12).foldl scanStep (k, 0, true)).2.1 = CodeW.Dig.plainNo 0 k := by
  rw [chunks0_eq]
  have h := foldl_scanStep_padded CodeW.wt0 [0, 0, 0] k (by rw [wt_meta.2.1]; exact hk)
  rw [wt_meta.1] at h
  exact h

theorem plainNo_eq_chunks1 (k : Nat) (hk : k < 512) :
    ((chunks1.flatMap unpack12).foldl scanStep (k, 0, true)).2.1 = CodeW.Dig.plainNo 1 k := by
  rw [chunks1_eq]
  have h := foldl_scanStep_padded CodeW.wt1 [0, 0, 0, 0] k (by rw [wt_meta.2.2.2.1]; exact hk)
  rw [wt_meta.2.2.1] at h
  exact h

theorem plainNo_eq_chunksM (r k : Nat) (hlo : 2 ≤ r) (hhi : r < 14) (hk : k < 255) :
    ((chunksM.flatMap unpack12).foldl scanStep (k, 0, true)).2.1 = CodeW.Dig.plainNo r k := by
  rw [chunksM_eq]
  have h := foldl_scanStep_padded CodeW.wtM [0] k (by rw [wt_meta.2.2.2.2.2.1]; exact hk)
  rw [wt_meta.2.2.2.2.1] at h
  unfold CodeW.Dig.plainNo
  rw [if_neg (by omega), if_neg (by omega), if_pos hhi]
  exact h

theorem plainNo_eq_chunks14 (k : Nat) (hk : k < 255) :
    ((chunks14.flatMap unpack12).foldl scanStep (k, 0, true)).2.1 = CodeW.Dig.plainNo 14 k := by
  rw [chunks14_eq]
  have h := foldl_scanStep_padded CodeW.wt14 [] k (by rw [wt_meta.2.2.2.2.2.2.2]; exact hk)
  rw [wt_meta.2.2.2.2.2.2.1] at h
  exact h

/-! ============================================================================
    SECTION 2: Machine Code Definitions (278 words at `0x6d1c`)
    ============================================================================ -/

abbrev HDR_BASE : Word := 0x6d1c#64
abbrev IDX_SCAN12 : Nat := 263

def W_SLLI_12_30 : BitVec 32 := 0x01e61613#32  -- slli x12, x12, 30
def W_ADD_12_14  : BitVec 32 := 0x00e60633#32  -- add  x12, x12, x14
def W_JALR_RA_X5 : BitVec 32 := 0x174280e7#32  -- jalr x1, x5, 372

/-- 6 words [0..6): copy salt from spill `0x1a000..0x1a008` to `ADDR_R97` (`0x1060..0x1068`), leaving `x5 = 0x1000`. -/
def saltCode : List (BitVec 32) := [
  0x0001a2b7#32,  -- lui  x5, 0x1a
  0x0002b303#32,  -- ld   x6, 0(x5)
  0x0082b383#32,  -- ld   x7, 8(x5)
  0x000012b7#32,  -- lui  x5, 0x1
  0x0662b023#32,  -- sd   x6, 0x60(x5)
  0x0672b423#32   -- sd   x7, 0x68(x5)
]

/-- 25 words [6..31): load top sibling at `mnodeA 36` (`0x3520`), divide `(nd / 2^19)` by `556185`, store to `ADDR_CARRY`. -/
def stripCode : List (BitVec 32) := [
  0x00003337#32,  --  0: lui  x6, 0x3
  0x52033383#32,  --  1: ld   x7, 0x520(x6)
  0x52833403#32,  --  2: ld   x8, 0x528(x6)
  0x0133d393#32,  --  3: srli x7, x7, 19
  0x02d41493#32,  --  4: slli x9, x8, 45
  0x009383b3#32,  --  5: add  x7, x7, x9
  0x01345413#32,  --  6: srli x8, x8, 19
  0x000884b7#32,  --  7: lui  x9, 0x88
  0xc9948493#32,  --  8: addi x9, x9, -871
  0x02945533#32,  --  9: divu x10, x8, x9
  0x029475b3#32,  -- 10: remu x11, x8, x9
  0x02059593#32,  -- 11: slli x11, x11, 32
  0x0203d613#32,  -- 12: srli x12, x7, 32
  0x00c585b3#32,  -- 13: add  x11, x11, x12
  0x0295d633#32,  -- 14: divu x12, x11, x9
  0x0295f5b3#32,  -- 15: remu x11, x11, x9
  0x02059593#32,  -- 16: slli x11, x11, 32
  0x02039393#32,  -- 17: slli x7, x7, 32
  0x0203d393#32,  -- 18: srli x7, x7, 32
  0x007585b3#32,  -- 19: add  x11, x11, x7
  0x0295d5b3#32,  -- 20: divu x11, x11, x9
  0x02061613#32,  -- 21: slli x12, x12, 32
  0x00b605b3#32,  -- 22: add  x11, x12, x11
  0x08b2b823#32,  -- 23: sd   x11, 0x90(x5)
  0x08a2bc23#32   -- 24: sd   x10, 0x98(x5)
]

/-- 5 words: load the two 30-bit halves of the 60-bit `v` into `x12` and `x14` and call `scan12Code`
    via `x31`; the routine combines the halves itself. -/
def chunkCode (v cur tgt : Nat) : List (BitVec 32) :=
  RvsPackP.encLI31 12#5 (v / 2 ^ 30) ++
  (RvsPackP.encLI31 14#5 (v % 2 ^ 30) ++ [RvsPackP.callAt (cur + 4) tgt])

def chunksCode : List Nat → Nat → Nat → List (BitVec 32)
  | [], _, _ => []
  | v :: vs, cur, tgt => chunkCode v cur tgt ++ chunksCode vs (cur + 5) tgt

def r0Init : List (BitVec 32) := [
  0x00001937#32,  -- lui  x18, 0x1
  0x50093503#32,  -- ld   x10, 0x500(x18)
  0x00000593#32,  -- addi x11, x0, 0
  0x00100693#32   -- addi x13, x0, 1
]

def r0StoreR1Init : List (BitVec 32) := [
  0x50b93023#32,  -- sd   x11, 0x500(x18)
  0x50893503#32,  -- ld   x10, 0x508(x18)
  0x00000593#32,  -- addi x11, x0, 0
  0x00100693#32   -- addi x13, x0, 1
]

def r1StoreMidInit : List (BitVec 32) := [
  0x50b93423#32,  -- sd   x11, 0x508(x18)
  0x57090993#32,  -- addi x19, x18, 0x570
  0x51090913#32   -- addi x18, x18, 0x510
]

def midLoad : List (BitVec 32) := [
  0x00093503#32,  -- ld   x10, 0(x18)
  0x00000593#32,  -- addi x11, x0, 0
  0x00100693#32   -- addi x13, x0, 1
]

def midStoreLoop : List (BitVec 32) := [
  0x00b93023#32,  -- sd   x11, 0(x18)
  0x00890913#32,  -- addi x18, x18, 8
  0xf9391ee3#32   -- bne  x18, x19, -100
]

def r14Init : List (BitVec 32) := [
  0x00093503#32,  -- ld   x10, 0(x18)
  0x00000593#32,  -- addi x11, x0, 0
  0x00100693#32   -- addi x13, x0, 1
]

def finishPre3 : List (BitVec 32) := [
  0x00b93023#32,  -- sd   x11, 0(x18)
  0x00fa0137#32,  -- lui  x2, 0xfa0
  0x000072b7#32   -- lui  x5, 0x7
]

def haltPrep : List (BitVec 32) := [
  0x00100293#32,  -- addi x5, x0, 1
  0x00000513#32   -- addi x10, x0, 0
]

def finishCode : List (BitVec 32) :=
  finishPre3 ++ [W_JALR_RA_X5] ++ haltPrep ++ [0x00000073#32]

def scan12Init : List (BitVec 32) := [0x00c00293#32]  -- addi x5, x0, 12

def scan12Body : List (BitVec 32) := [
  0x01f67313#32,  -- andi x6, x12, 31
  0x00565613#32,  -- srli x12, x12, 5
  0x006533b3#32,  -- sltu x7, x10, x6
  0x0013c393#32,  -- xori x7, x7, 1
  0x0076f6b3#32,  -- and  x13, x13, x7
  0x40d003b3#32,  -- sub  x7, x0, x13
  0x00737333#32,  -- and  x6, x6, x7
  0x40650533#32,  -- sub  x10, x10, x6
  0x00d585b3#32,  -- add  x11, x11, x13
  0xfff28293#32,  -- addi x5, x5, -1
  0xfc029ce3#32   -- bne  x5, x0, -40
]

def scan12Core : List (BitVec 32) :=
  scan12Init ++ scan12Body ++ [RvsPackP.W_RET_T6]

/-- The scan routine as the chunks call it: `x12 := (x12 << 30) + x14`, then the scan proper. -/
def scan12Code : List (BitVec 32) :=
  [W_SLLI_12_30] ++ ([W_ADD_12_14] ++ scan12Core)

def headerCodeImpl : List (BitVec 32) :=
  saltCode ++ stripCode ++
  r0Init ++ chunksCode chunks0 35 IDX_SCAN12 ++
  r0StoreR1Init ++ chunksCode chunks1 99 IDX_SCAN12 ++
  r1StoreMidInit ++
  midLoad ++ chunksCode chunksM 180 IDX_SCAN12 ++ midStoreLoop ++
  r14Init ++ chunksCode chunks14 206 IDX_SCAN12 ++
  finishCode ++ scan12Code

theorem chunkCode_len (v cur tgt : Nat) : (chunkCode v cur tgt).length = 5 := by
  simp [chunkCode, RvsPackP.encLI31]

theorem chunksCode_len (vs : List Nat) (cur tgt : Nat) :
    (chunksCode vs cur tgt).length = 5 * vs.length := by
  induction vs generalizing cur with
  | nil => rfl
  | cons v vs ih =>
    simp only [chunksCode, List.length_append, chunkCode_len, ih, List.length_cons]
    omega

theorem headerCodeImpl_len : headerCodeImpl.length = 278 := by
  simp only [headerCodeImpl, List.length_append, chunksCode_len,
    show saltCode.length = 6 from rfl,
    show stripCode.length = 25 from rfl,
    show r0Init.length = 4 from rfl,
    show chunks0.length = 12 from rfl,
    show r0StoreR1Init.length = 4 from rfl,
    show chunks1.length = 15 from rfl,
    show r1StoreMidInit.length = 3 from rfl,
    show midLoad.length = 3 from rfl,
    show chunksM.length = 4 from rfl,
    show midStoreLoop.length = 3 from rfl,
    show r14Init.length = 3 from rfl,
    show chunks14.length = 10 from rfl,
    show finishCode.length = 7 from rfl,
    show scan12Code.length = 15 from rfl]

/-! ============================================================================
    SECTION 3: Symbolic Blocks & Single-Instruction Steppers
    ============================================================================ -/

def strip0 : List (BitVec 32) := stripCode.take 11
def strip1 : List (BitVec 32) := (stripCode.drop 11).take 5
def strip2 : List (BitVec 32) := (stripCode.drop 16).take 9

shrincs_block saltBlk       := symRun {} saltCode       0x1000#64 6
shrincs_block strip0Blk     := symRun {} strip0         0x1000#64 11
shrincs_block strip1Blk     := symRun {} strip1         0x1000#64 5
shrincs_block strip2Blk     := symRun {} strip2         0x1000#64 9
shrincs_block r0InitBlk     := symRun {} r0Init         0x1000#64 4
shrincs_block r0StoreBlk    := symRun {} r0StoreR1Init  0x1000#64 4
shrincs_block r1StoreBlk    := symRun {} r1StoreMidInit 0x1000#64 3
shrincs_block midLoadBlk    := symRun {} midLoad        0x1000#64 3
shrincs_block midStoreBlk   := symRun {} midStoreLoop   0x1000#64 3
shrincs_block r14InitBlk    := symRun {} r14Init        0x1000#64 3
shrincs_block finishPre3Blk := symRun {} finishPre3     0x1000#64 3
shrincs_block haltPrepBlk   := symRun {} haltPrep       0x1000#64 2
shrincs_block scan12InitBlk := symRun {} scan12Init     0x1000#64 1
shrincs_block scan12BodyBlk := symRun {} scan12Body     0x1000#64 11

theorem decode_slli_12_30 : decodeInstruction W_SLLI_12_30 = some (.base (.SLLI .x12 .x12 30#6)) := rfl
theorem decode_add_12_14  : decodeInstruction W_ADD_12_14  = some (.base (.ADD .x12 .x12 .x14)) := rfl
theorem decode_jalr_ra_x5 : decodeInstruction W_JALR_RA_X5 = some (.base (.JALR .x1 .x5 372#12)) := rfl

theorem step_slli_12_30 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_SLLI_12_30]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 ((s.setReg .x12 (s.getReg .x12 <<< 30)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.SLLI .x12 .x12 30#6)) := by
    rw [hc.fetch s hpc, decode_slli_12_30]
  have hs : ordinaryStep s (.base (.SLLI .x12 .x12 30#6)) =
      some ((s.setReg .x12 (s.getReg .x12 <<< 30)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_add_12_14 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_ADD_12_14]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 ((s.setReg .x12 (s.getReg .x12 + s.getReg .x14)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.ADD .x12 .x12 .x14)) := by
    rw [hc.fetch s hpc, decode_add_12_14]
  have hs : ordinaryStep s (.base (.ADD .x12 .x12 .x14)) =
      some ((s.setReg .x12 (s.getReg .x12 + s.getReg .x14)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_jalr_ra_x5 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_JALR_RA_X5]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 ((s.setReg .x1 (pc + 4#64)).setPC ((s.getReg .x5 + signExtend12 372#12) &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x1 .x5 372#12)) := by
    rw [hc.fetch s hpc, decode_jalr_ra_x5]
  have hs : ordinaryStep s (.base (.JALR .x1 .x5 372#12)) =
      some ((s.setReg .x1 (pc + 4#64)).setPC ((s.getReg .x5 + signExtend12 372#12) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem align4_mask (n : Nat) (_hn : 0x6d1c + 4 * n < 2 ^ 64) :
    (HDR_BASE + BitVec.ofNat 64 (4 * n)) &&& ~~~1#64 = HDR_BASE + BitVec.ofNat 64 (4 * n) := by
  have heq : HDR_BASE + BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 (0x6d1c + 4 * n) := by
    exact bv_ofNat_add 0x6d1c (4 * n)
  rw [heq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h0 : (0x6d1c + 4 * n).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp; omega
    simp [h0]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]; simp
    simp [h1]

/-! ============================================================================
    SECTION 4: `scan12Code`, `chunkCode`, and `chunksCode` Correctness
    ============================================================================ -/

private theorem bv_and31 (v : Nat) (_hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v) &&& 31#64 = BitVec.ofNat 64 (v % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow]
  by_cases h5 : i < 5
  · have h31 : (31 : Nat).testBit i = true := by interval_cases i <;> decide
    simp [h5, h31]
  · have h31 : (31 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h5, h31]

private theorem bv_shr5 (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v >>> 5 = BitVec.ofNat 64 (v / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hv,
    bv_ofNat_toNat_of_lt (by omega)]

private theorem scan12_body_step {im : Image} {pc : Word}
    (hc : CodeAt im pc scan12Body) (s : MachineState) (hpc : s.pc = pc)
    (cnt : Nat) (hcnt1 : 1 ≤ cnt) (hcnt12 : cnt ≤ 12)
    (v : Nat) (hv : v < 2 ^ 64)
    (st : Nat × Nat × Bool) (hrem : st.1 < 2 ^ 64) (hidx : st.2.1 + 1 < 2 ^ 64)
    (hx5 : s.getReg .x5 = w cnt) (hx10 : s.getReg .x10 = w st.1)
    (hx11 : s.getReg .x11 = w st.2.1) (hx12 : s.getReg .x12 = w v)
    (hx13 : s.getReg .x13 = w (if st.2.2 then 1 else 0)) :
    let st' := scanStep st (v % 32)
    ∃ t, Steps im s 11 11 t ∧
      t.pc = (if cnt = 1 then pc + 44#64 else pc) ∧
      t.getReg .x5 = w (cnt - 1) ∧
      t.getReg .x10 = w st'.1 ∧
      t.getReg .x11 = w st'.2.1 ∧
      t.getReg .x12 = w (v / 32) ∧
      t.getReg .x13 = w (if st'.2.2 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s t ∧
      t.mem = s.mem := by
  intro st'
  have hst := symRun_reloc scan12BodyBlk rfl hc s hpc (by simp [Result.obligs, scan12BodyBlk.res, Oblig.all])
  set t := scan12BodyBlk.res.st.toState s (scan12BodyBlk.res.pc.eval s + (pc - 0x1000#64)) with ht_def
  have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s t :=
    SymState.regsPreserved rfl s _
  have hmem : t.mem = s.mem := by
    apply funext; intro a; exact SymState.memEq_of_nil rfl s _ a
  have hw_eq : (w v : Word) &&& 31#64 = w (v % 32) := bv_and31 v hv
  have hshr_eq : (w v : Word) >>> 5 = w (v / 32) := bv_shr5 v hv
  have hcnt_dec : (w cnt : Word) + 0xffffffffffffffff#64 = w (cnt - 1) := by
    have : cnt = (cnt - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact bv_add_neg_one (by omega)
  have hult : (w st.1 : Word).ult (w (v % 32)) = decide (st.1 < v % 32) := by
    unfold BitVec.ult w
    rw [bv_ofNat_toNat_of_lt hrem, bv_ofNat_toNat_of_lt (by omega)]
  have hcnt_ne : ((w (cnt - 1) : Word) != 0#64) = decide (cnt ≠ 1) := by
    by_cases h1 : cnt = 1
    · subst h1; decide
    · have hne : (w (cnt - 1) : Word) ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        rw [w, bv_ofNat_toNat_of_lt (by omega)] at this
        simp at this; omega
      simp [h1, bne_iff_ne, hne]
  have hpc_eq : t.pc = if cnt = 1 then pc + 44#64 else pc := by
    simp only [ht_def, SymState.toState_pc, scan12BodyBlk.res, E.eval, BinOp.eval, CmpOp.eval,
      hx5, hcnt_dec, hcnt_ne]
    by_cases h1 : cnt = 1
    · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 pc 44#64
    · simp only [h1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have h := bv_reloc_eq pc 0x1000#64 0#64 rfl
      rw [BitVec.add_zero] at h
      exact h
  have ht5 : t.getReg .x5 = w (cnt - 1) := by
    simp only [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
      hx5, hcnt_dec]
  have ht12 : t.getReg .x12 = w (v / 32) := by
    simp only [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
      hx12]
    exact hshr_eq
  -- Active / rem / idx case analysis on `st.2.2` and `v % 32 ≤ st.1`
  have h_act_rem_idx :
      t.getReg .x10 = w st'.1 ∧ t.getReg .x11 = w st'.2.1 ∧
      t.getReg .x13 = w (if st'.2.2 then 1 else 0) := by
    rcases st with ⟨rem, idx, act⟩
    dsimp only at hrem hidx hx10 hx11 hx13 st'
    cases act with
    | false =>
      have hst'_eq : st' = (rem, idx, false) := rfl
      rw [hst'_eq]
      by_cases hlt : rem < v % 32 <;>
        simp [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
          hx10, hx11, hx12, hx13, hw_eq, hult, hlt, w]
    | true =>
      by_cases hle : v % 32 ≤ rem
      · have hnotlt : ¬ (rem < v % 32) := by omega
        have hst'_eq : st' = (rem - v % 32, idx + 1, true) := by simp [st', scanStep, hle]
        rw [hst'_eq]
        refine ⟨?_, ?_, ?_⟩
        · simp only [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval,
            BinOp.eval, hx10, hx12, hx13, hw_eq, hult, hnotlt, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          change BitVec.ofNat 64 rem - (BitVec.ofNat 64 (v % 32) &&&
            (0#64 - (BitVec.ofNat 64 1 &&& (0#64 ^^^ 1#64)))) = BitVec.ofNat 64 (rem - v % 32)
          rw [show (0#64 - (BitVec.ofNat 64 1 &&& (0#64 ^^^ 1#64)) : Word) = BitVec.allOnes 64 from rfl,
            BitVec.and_allOnes]
          exact bv_ofNat_sub hle hrem
        · simp only [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval,
            BinOp.eval, hx10, hx11, hx12, hx13, hw_eq, hult, hnotlt, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          change BitVec.ofNat 64 idx + (BitVec.ofNat 64 1 &&& (0#64 ^^^ 1#64)) = BitVec.ofNat 64 (idx + 1)
          rw [show (BitVec.ofNat 64 1 &&& (0#64 ^^^ 1#64) : Word) = BitVec.ofNat 64 1 from rfl]
          exact bv_ofNat_add idx 1
        · simp only [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval,
            BinOp.eval, hx10, hx12, hx13, hw_eq, hult, hnotlt, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          rfl
      · have hlt : rem < v % 32 := by omega
        have hst'_eq : st' = (rem, idx, false) := by simp [st', scanStep, hle]
        rw [hst'_eq]
        simp [ht_def, SymState.toState_getReg, scan12BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
          hx10, hx11, hx12, hx13, hw_eq, hult, hlt, w]
  exact ⟨t, hst, hpc_eq, ht5, h_act_rem_idx.1, h_act_rem_idx.2.1, ht12, h_act_rem_idx.2.2,
    hreg, hmem⟩

private theorem unpackN_succ (n v : Nat) :
    unpackN (n + 1) v = (v % 32) :: unpackN n (v / 32) := by
  unfold unpackN
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Function.comp_def, List.cons.injEq, true_and]
  refine List.map_congr_left fun j _ => ?_
  rw [Nat.div_div_eq_div_mul, show 32 * 2 ^ (5 * j) = 2 ^ (5 * (j + 1)) by
    rw [show 5 * (j + 1) = 5 + 5 * j by omega, pow_add]; rfl]

private theorem scan12_body_loop {im : Image} {pc : Word}
    (hc : CodeAt im pc scan12Body) (n : Nat) (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    ∀ (s : MachineState), s.pc = pc →
      ∀ (v : Nat), v < 2 ^ 64 →
      ∀ (st : Nat × Nat × Bool), st.1 < 2 ^ 64 → st.2.1 + n < 2 ^ 64 →
      s.getReg .x5 = w n → s.getReg .x10 = w st.1 →
      s.getReg .x11 = w st.2.1 → s.getReg .x12 = w v →
      s.getReg .x13 = w (if st.2.2 then 1 else 0) →
      let st' := (unpackN n v).foldl scanStep st
      ∃ t, Steps im s (11 * n) (11 * n) t ∧
        t.pc = pc + 44#64 ∧
        t.getReg .x10 = w st'.1 ∧
        t.getReg .x11 = w st'.2.1 ∧
        t.getReg .x13 = w (if st'.2.2 then 1 else 0) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s t ∧
        t.mem = s.mem := by
  induction n with
  | zero => omega
  | succ m ih =>
    intro s hpc v hv st hrem hidx hx5 hx10 hx11 hx12 hx13
    obtain ⟨u, hu_st, hu_pc, hu5, hu10, hu11, hu12, hu13, hu_reg, hu_mem⟩ :=
      scan12_body_step hc s hpc (m + 1) hn1 hn12 v hv st hrem (by omega) hx5 hx10 hx11 hx12 hx13
    rw [unpackN_succ, List.foldl_cons]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte] at hu_pc
      exact ⟨u, by simpa using hu_st, hu_pc, hu10, hu11, hu13, hu_reg, hu_mem⟩
    · have hm1 : 1 ≤ m := by omega
      have hne : m + 1 ≠ 1 := by omega
      rw [if_neg hne] at hu_pc
      have hrem1 : (scanStep st (v % 32)).1 < 2 ^ 64 := by
        unfold scanStep; split_ifs <;> dsimp only <;> omega
      have hidx1 : (scanStep st (v % 32)).2.1 + m < 2 ^ 64 := by
        unfold scanStep; split_ifs <;> dsimp only <;> omega
      obtain ⟨t, ht_st, ht_pc, ht10, ht11, ht13, ht_reg, ht_mem⟩ :=
        ih hm1 (by omega) u hu_pc (v / 32) (by omega) (scanStep st (v % 32)) hrem1 hidx1
          (by simpa using hu5) hu10 hu11 hu12 hu13
      refine ⟨t, ?_, ht_pc, ht10, ht11, ht13, hu_reg.trans ht_reg (by decide) (by decide),
        ht_mem.trans hu_mem⟩
      simpa [show 11 + 11 * m = 11 * (m + 1) by omega] using hu_st.trans ht_st

theorem scan12_run {im : Image} {pc : Word}
    (hc : CodeAt im pc scan12Core) (s : MachineState) (hpc : s.pc = pc)
    (v : Nat) (hv : v < 2 ^ 64)
    (st : Nat × Nat × Bool) (hrem : st.1 < 2 ^ 64) (hidx : st.2.1 + 12 < 2 ^ 64)
    (hx10 : s.getReg .x10 = w st.1) (hx11 : s.getReg .x11 = w st.2.1)
    (hx12 : s.getReg .x12 = w v) (hx13 : s.getReg .x13 = w (if st.2.2 then 1 else 0)) :
    let st' := (unpack12 v).foldl scanStep st
    ∃ t, Steps im s 134 134 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x10 = w st'.1 ∧
      t.getReg .x11 = w st'.2.1 ∧
      t.getReg .x13 = w (if st'.2.2 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s t ∧
      t.mem = s.mem := by
  have hc0 : CodeAt im pc scan12Init := RvsPackP.CodeAt.append_left (by simpa [scan12Core, List.append_assoc] using hc)
  have hc12 : CodeAt im (pc + 4#64) (scan12Body ++ [RvsPackP.W_RET_T6]) := by
    have h := RvsPackP.CodeAt.append_right (a := scan12Init) (b := scan12Body ++ [RvsPackP.W_RET_T6])
      (by simpa [scan12Core, List.append_assoc] using hc)
    simpa [scan12Init] using h
  have hc1 : CodeAt im (pc + 4#64) scan12Body := RvsPackP.CodeAt.append_left hc12
  have hc2 : CodeAt im (pc + 48#64) [RvsPackP.W_RET_T6] := by
    have h := RvsPackP.CodeAt.append_right hc12
    have he : pc + 4#64 + BitVec.ofNat 64 (4 * scan12Body.length) = pc + 48#64 := by
      rw [show scan12Body.length = 11 from rfl, BitVec.add_assoc]; rfl
    exact he ▸ h
  have hs0 := symRun_reloc scan12InitBlk rfl hc0 s hpc (by simp [Result.obligs, scan12InitBlk.res, Oblig.all])
  set u0 := scan12InitBlk.res.st.toState s (scan12InitBlk.res.pc.eval s + (pc - 0x1000#64))
  have hu0_pc : u0.pc = pc + 4#64 := bv_reloc_pc0 pc 4#64
  have hu0_reg : RegsPreserved [.x5] s u0 := SymState.regsPreserved rfl s _
  have hu0_mem : u0.mem = s.mem := funext fun a => SymState.memEq_of_nil rfl s _ a
  have hu0_x5 : u0.getReg .x5 = w 12 := rfl
  obtain ⟨u1, hs1, hu1_pc, hu1_10, hu1_11, hu1_13, hu1_reg, hu1_mem⟩ :=
    scan12_body_loop hc1 12 (by decide) le_rfl u0 hu0_pc v hv st hrem hidx hu0_x5
      ((hu0_reg .x10 (by decide)).trans hx10) ((hu0_reg .x11 (by decide)).trans hx11)
      ((hu0_reg .x12 (by decide)).trans hx12) ((hu0_reg .x13 (by decide)).trans hx13)
  have hu1_pc' : u1.pc = pc + 48#64 := by rw [hu1_pc, BitVec.add_assoc]; rfl
  have hs2 := RvsPackP.step_ret_t6 hc2 u1 hu1_pc'
  have hx31 : u1.getReg .x31 = s.getReg .x31 :=
    (hu1_reg .x31 (by decide)).trans (hu0_reg .x31 (by decide))
  refine ⟨u1.setPC (u1.getReg .x31 &&& ~~~1#64), (hs0.trans hs1).trans hs2, ?_,
    hu1_10, hu1_11, hu1_13, ?_, hu1_mem.trans hu0_mem⟩
  · change u1.getReg .x31 &&& ~~~1#64 = s.getReg .x31 &&& ~~~1#64
    rw [hx31]
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact (hu1_reg r hr).trans (hu0_reg r (by
      intro hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact hr (by decide)))

theorem chunk_run {im : Image} {cur : Nat} {v : Nat}
    (hv : v < 2 ^ 60) (hcur : cur + 4 < IDX_SCAN12)
    (hc : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * cur)) (chunkCode v cur IDX_SCAN12))
    (hscan : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) scan12Code)
    (s : MachineState) (hpc : s.pc = HDR_BASE + BitVec.ofNat 64 (4 * cur))
    (st : Nat × Nat × Bool) (hrem : st.1 < 2 ^ 64) (hidx : st.2.1 + 12 < 2 ^ 64)
    (hx10 : s.getReg .x10 = w st.1) (hx11 : s.getReg .x11 = w st.2.1)
    (hx13 : s.getReg .x13 = w (if st.2.2 then 1 else 0)) :
    let st' := (unpack12 v).foldl scanStep st
    ∃ t, Steps im s 141 141 t ∧
      t.pc = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5)) ∧
      t.getReg .x10 = w st'.1 ∧
      t.getReg .x11 = w st'.2.1 ∧
      t.getReg .x13 = w (if st'.2.2 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s t ∧
      t.mem = s.mem := by
  have hhi_lt : v / 2 ^ 30 < 2 ^ 30 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hv (by decide))
  have hlo_lt : v % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
  -- Split chunkCode into its 3 pieces
  unfold chunkCode at hc
  have h0 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * cur)) (RvsPackP.encLI31 12#5 (v / 2 ^ 30)) :=
    RvsPackP.CodeAt.append_left hc
  have hr1 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 2)))
      (RvsPackP.encLI31 14#5 (v % 2 ^ 30) ++ [RvsPackP.callAt (cur + 4) IDX_SCAN12]) := by
    have h := RvsPackP.CodeAt.append_right hc
    rw [show (RvsPackP.encLI31 12#5 (v / 2 ^ 30)).length = 2 from rfl, RvsPackP.pc_add_off] at h
    exact h
  have h2 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 2))) (RvsPackP.encLI31 14#5 (v % 2 ^ 30)) :=
    RvsPackP.CodeAt.append_left hr1
  have h4 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 4))) [RvsPackP.callAt (cur + 4) IDX_SCAN12] := by
    have h := RvsPackP.CodeAt.append_right hr1
    rw [show (RvsPackP.encLI31 14#5 (v % 2 ^ 30)).length = 2 from rfl, RvsPackP.pc_add_off] at h
    exact h
  -- Split the scan routine into its two combining words and the scan proper
  unfold scan12Code at hscan
  have hj1 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) [W_SLLI_12_30] :=
    RvsPackP.CodeAt.append_left hscan
  have hjr : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 1))) ([W_ADD_12_14] ++ scan12Core) := by
    have h := RvsPackP.CodeAt.append_right hscan
    rw [List.length_singleton, RvsPackP.pc_add_off] at h
    exact h
  have hj2 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 1))) [W_ADD_12_14] :=
    RvsPackP.CodeAt.append_left hjr
  have hcore : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 2))) scan12Core := by
    have h := RvsPackP.CodeAt.append_right hjr
    rw [List.length_singleton, RvsPackP.pc_add_off] at h
    exact h
  -- Step 0: li31 x12, v / 2^30
  have st0 := RvsPackP.step_li31 (rd := 12#5) (by decide) hhi_lt h0 s hpc
  set s1 := (s.setReg .x12 (w (v / 2 ^ 30))).setPC (HDR_BASE + BitVec.ofNat 64 (4 * cur) + 8#64)
  have hs1_pc : s1.pc = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 2)) := by
    change HDR_BASE + BitVec.ofNat 64 (4 * cur) + 8#64 = _
    simpa [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl] using RvsPackP.pc_add_off HDR_BASE cur 2
  -- Step 1: li31 x14, v % 2^30
  have st1 := RvsPackP.step_li31 (rd := 14#5) (by decide) hlo_lt h2 s1 hs1_pc
  set s2 := (s1.setReg .x14 (w (v % 2 ^ 30))).setPC (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 2)) + 8#64)
  have hs2_pc : s2.pc = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 4)) := by
    change HDR_BASE + BitVec.ofNat 64 (4 * (cur + 2)) + 8#64 = _
    simpa [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl] using RvsPackP.pc_add_off HDR_BASE (cur + 2) 2
  -- Step 2: call the scan routine
  have st2 := RvsPackP.step_callAt hcur (by unfold IDX_SCAN12; omega) h4 s2 hs2_pc
  set s3 := (s2.setReg .x31 (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5)))).setPC
    (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12))
  -- Step 3: slli x12, x12, 30
  have st3 := step_slli_12_30 hj1 s3 rfl
  set s4 := (s3.setReg .x12 (s3.getReg .x12 <<< 30)).setPC (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12) + 4#64)
  have hs4_pc : s4.pc = HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 1)) := by
    change HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12) + 4#64 = _
    exact RvsPackP.pc_add4 HDR_BASE IDX_SCAN12
  -- Step 4: add x12, x12, x14
  have st4 := step_add_12_14 hj2 s4 hs4_pc
  set s5 := (s4.setReg .x12 (s4.getReg .x12 + s4.getReg .x14)).setPC
    (HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 1)) + 4#64)
  have hs5_pc : s5.pc = HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 2)) := by
    change HDR_BASE + BitVec.ofNat 64 (4 * (IDX_SCAN12 + 1)) + 4#64 = _
    exact RvsPackP.pc_add4 HDR_BASE (IDX_SCAN12 + 1)
  -- Check x12 = w v in s5
  have hs5_x12 : s5.getReg .x12 = w v := by
    have h12 : s5.getReg .x12 = (w (v / 2 ^ 30) <<< 30) + w (v % 2 ^ 30) := rfl
    rw [h12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, w, w,
      bv_ofNat_toNat_of_lt (by omega : v / 2 ^ 30 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : v % 2 ^ 30 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : v < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v / 2 ^ 30 * 2 ^ 30 < 2 ^ 64)]
    have hdm := Nat.div_add_mod v (2 ^ 30)
    have : v / 2 ^ 30 * 2 ^ 30 + v % 2 ^ 30 = v := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hs5_reg : ∀ r : Reg, r ∉ ([.x12, .x14, .x31] : List Reg) → s5.getReg r = s.getReg r := by
    intro r hr; cases r <;> first | rfl | exact absurd (by decide) hr
  -- Step 5: run the scan proper
  obtain ⟨t, st5, ht_pc, ht10, ht11, ht13, ht_reg, ht_mem⟩ :=
    scan12_run hcore s5 hs5_pc v (lt_trans hv (by decide)) st hrem hidx
      ((hs5_reg .x10 (by decide)).trans hx10) ((hs5_reg .x11 (by decide)).trans hx11)
      hs5_x12 ((hs5_reg .x13 (by decide)).trans hx13)
  have ht_pc' : t.pc = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5)) := by
    rw [ht_pc]
    have hx31 : s5.getReg .x31 = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5)) := rfl
    rw [hx31]
    exact align4_mask (cur + 5) (by unfold IDX_SCAN12 at hcur; omega)
  refine ⟨t, ((((st0.trans st1).trans st2).trans st3).trans st4).trans st5,
    ht_pc', ht10, ht11, ht13, ?_, ht_mem⟩
  intro r hr
  have h1 : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13] : List Reg) := by
    intro hm; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
  have h2 : r ∉ ([.x12, .x14, .x31] : List Reg) := by
    intro hm; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
  exact (ht_reg r h1).trans (hs5_reg r h2)

theorem chunks_run {im : Image} (vs : List Nat) (cur : Nat)
    (hvs : ∀ v ∈ vs, v < 2 ^ 60) (hfit : cur + 5 * vs.length ≤ IDX_SCAN12)
    (hc : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * cur)) (chunksCode vs cur IDX_SCAN12))
    (hscan : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) scan12Code)
    (s : MachineState) (hpc : s.pc = HDR_BASE + BitVec.ofNat 64 (4 * cur))
    (st : Nat × Nat × Bool) (hrem : st.1 < 2 ^ 64) (hidx : st.2.1 + 12 * vs.length < 2 ^ 64)
    (hx10 : s.getReg .x10 = w st.1) (hx11 : s.getReg .x11 = w st.2.1)
    (hx13 : s.getReg .x13 = w (if st.2.2 then 1 else 0)) :
    let st' := (vs.flatMap unpack12).foldl scanStep st
    ∃ t, Steps im s (141 * vs.length) (141 * vs.length) t ∧
      t.pc = HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5 * vs.length)) ∧
      t.getReg .x10 = w st'.1 ∧
      t.getReg .x11 = w st'.2.1 ∧
      t.getReg .x13 = w (if st'.2.2 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s t ∧
      t.mem = s.mem := by
  induction vs generalizing cur s st with
  | nil =>
    exact ⟨s, Steps.refl s, by simpa using hpc, hx10, hx11, hx13, fun _ _ => rfl, rfl⟩
  | cons v vs ih =>
    simp only [List.length_cons] at hfit hidx ⊢
    unfold chunksCode at hc
    have hc1 := RvsPackP.CodeAt.append_left hc
    have hc2 : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * (cur + 5))) (chunksCode vs (cur + 5) IDX_SCAN12) := by
      have h := RvsPackP.CodeAt.append_right hc
      rw [chunkCode_len, RvsPackP.pc_add_off] at h
      exact h
    obtain ⟨u, hu_st, hu_pc, hu10, hu11, hu13, hu_reg, hu_mem⟩ :=
      chunk_run (hvs v List.mem_cons_self) (by omega) hc1 hscan s hpc st hrem (by omega) hx10 hx11 hx13
    have hrem1 : ((unpack12 v).foldl scanStep st).1 ≤ st.1 := by
      suffices ∀ (ws : List Nat) (p : Nat × Nat × Bool), (ws.foldl scanStep p).1 ≤ p.1 from this _ _
      intro ws; induction ws with
      | nil => intro _; exact le_rfl
      | cons a as iha =>
        intro p; rw [List.foldl_cons]
        refine (iha _).trans ?_
        unfold scanStep; split_ifs <;> omega
    have hidx1 : ((unpack12 v).foldl scanStep st).2.1 ≤ st.2.1 + 12 := by
      suffices ∀ (ws : List Nat) (p : Nat × Nat × Bool), (ws.foldl scanStep p).2.1 ≤ p.2.1 + ws.length by
        have h := this (unpack12 v) st
        simpa [unpack12] using h
      intro ws; induction ws with
      | nil => intro _; simp
      | cons a as iha =>
        intro p; rw [List.foldl_cons, List.length_cons]
        have h := iha (scanStep p a)
        have hstep : (scanStep p a).2.1 ≤ p.2.1 + 1 := by
          unfold scanStep; split_ifs <;> dsimp only <;> omega
        omega
    obtain ⟨t, ht_st, ht_pc, ht10, ht11, ht13, ht_reg, ht_mem⟩ :=
      ih (cur + 5) (fun x hx => hvs x (List.mem_cons_of_mem v hx)) (by omega) hc2 u hu_pc
        ((unpack12 v).foldl scanStep st) (by omega) (by omega) hu10 hu11 hu13
    rw [List.flatMap_cons, List.foldl_append]
    refine ⟨t, ?_, ?_, ht10, ht11, ht13, hu_reg.trans ht_reg (by decide) (by decide), ht_mem.trans hu_mem⟩
    · simpa [show 141 + 141 * vs.length = 141 * (vs.length + 1) by omega] using hu_st.trans ht_st
    · rw [ht_pc]; congr 2; omega

/-! ============================================================================
    SECTION 5: Salt Restoration & Top-Sibling Strip Correctness
    ============================================================================ -/

theorem salt_words_of_spill {s : MachineState} {x : BitVec 256} {fuel i j : Nat} {pos : HTPos}
    (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    s.getMem 0x1a000#64 = r.extractLsb' 0 64 ∧
    s.getMem 0x1a008#64 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  intro r
  have he : StrideRun.value (s.getMem 0x1a000#64) (s.getMem 0x1a008#64) = r.toNat :=
    hspill.salt.trans (StrideRun.salt_eq x i).symm
  have hl := (s.getMem 0x1a000#64).isLt
  have hr : r.toNat < 2 ^ 91 := r.isLt
  unfold StrideRun.value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      SALT_HI, SALT_BITS] <;> omega

theorem salt_run {im : Image} {pc : Word} (hc : CodeAt im pc saltCode)
    {s : MachineState} (hpc : s.pc = pc)
    {x : BitVec 256} {fuel i j : Nat} {pos : HTPos} (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc + 24#64 ∧ t.getReg .x5 = 0x1000#64 ∧
      t.getMem ADDR_R97 = r.extractLsb' 0 64 ∧
      t.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 ∧
      MemEqOutside [(0x1060, 0x1070)] s t := by
  intro r
  obtain ⟨hw0, hw1⟩ := salt_words_of_spill hspill
  have hst := symRun_reloc saltBlk rfl hc s hpc (by
    simp only [Result.obligs, saltBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; try decide)
  set t := saltBlk.res.st.toState s (saltBlk.res.pc.eval s + (pc - 0x1000#64))
  have hm : MemEqOutside [(0x1060, 0x1070)] s t := by
    intro a ha
    have hout := ha (0x1060, 0x1070) List.mem_cons_self
    rw [show t = _ from rfl, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv heq
    simp only [saltBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (subst a; simp [Addr.eval] at hout)
  refine ⟨t, hst, bv_reloc_pc0 pc 24#64, rfl, ?_, ?_, hm⟩
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw0
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw1

private theorem getLastD_indep {α : Type} (y : α) (ys : List α) (d₁ d₂ : α) :
    (y :: ys).getLastD d₁ = (y :: ys).getLastD d₂ := by
  induction ys generalizing y d₁ d₂ with
  | nil => rfl
  | cons z zs ih => exact ih z y d₂

private theorem getD_last_eq_getLastD {α : Type} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getD (xs.length - 1) d = xs.getLastD d ∧ xs.getLastD d ∈ xs := by
  induction xs generalizing d with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ih d (List.cons_ne_nil y ys)
      have hsame := getLastD_indep y ys x d
      change (y :: ys).getD ((y :: ys).length - 1) d = (y :: ys).getLastD x ∧
        (y :: ys).getLastD x ∈ x :: y :: ys
      rw [hsame]
      exact ⟨h1, List.mem_cons_of_mem x h2⟩

/-- Slot 36 (`mnodeA 36 = 0x3520`) holds the last node of layer 3's path, which is `InMerkle`. -/
theorem top_slot_of_layers {s : MachineState} {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (hlim : Limits gd f os) (hl : ∀ l < 4, LayerInMem s gd.pos l (os l)) :
    NodeAt s 0x3520#64 ((os 3).path.getLastD 0) ∧ InMerkle ((os 3).path.getLastD 0) := by
  have h0 : shallow 0 gd.pos.lf0.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf0.isLt)
  have h2 : shallow 2 gd.pos.lf2.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf2.isLt)
  have flags (l x : Nat) : shallow l x = 0 ∨ shallow l x = 1 := by unfold shallow; split <;> simp
  have hslot : laySlot gd.pos 3 + layLen gd.pos 3 = 36 ∧ 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by
    simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, h0, h2]
    rcases flags 1 gd.pos.lf1.val with h1 | h1 <;> rcases flags 3 gd.pos.lf3.val with h3 | h3 <;>
      rw [h1, h3] <;> decide
  have hlen : (os 3).path.length = pathLen 3 (gd.pos.leafAt 3) := hlim.lengths 3 (by decide)
  have hne : (os 3).path ≠ [] := by
    intro hemp; rw [hemp] at hlen; simp at hlen; omega
  have hidx_lt : layLen gd.pos 3 < pathLen 3 (gd.pos.leafAt 3) - 1 := by
    unfold layLen; simp; omega
  have hidx_last : layLen gd.pos 3 + 1 = (os 3).path.length - 1 := by
    rw [hlen]; unfold layLen; simp; omega
  obtain ⟨hgetLast0, hmem⟩ := getD_last_eq_getLastD (os 3).path 0 hne
  have hgetLast : (os 3).path.getD (layLen gd.pos 3 + 1) 0 = (os 3).path.getLastD 0 := by
    rw [hidx_last]; exact hgetLast0
  have hnode := (hl 3 (by decide)).path (layLen gd.pos 3) hidx_lt
  rw [hslot.1, hgetLast] at hnode
  exact ⟨hnode, hlim.values 3 (by decide) _ hmem⟩

/-- Pure arithmetic for dividing `(nd / 2^19)` by `D = 556185 = 5 * 111237` in 3 chunks (`45 + 32 + 32` bits). -/
private theorem strip_div_math (nd : Node) (hnd : InMerkle nd) :
    let lo := (nodeLo0 nd).toNat
    let hi := (nodeLo1 nd).toNat
    let xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
    let xHi := hi / 2 ^ 19
    let D := 556185
    let qHi := xHi / D
    let rHi := xHi % D
    let v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
    let q1 := v1 / D
    let r1 := v1 % D
    let v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
    let q0 := v0 / D
    xLo < 2 ^ 64 ∧ xHi < 2 ^ 64 ∧ v1 < 2 ^ 64 ∧ v0 < 2 ^ 64 ∧
    qHi < 2 ^ 64 ∧ q1 < 2 ^ 32 ∧ q0 < 2 ^ 32 ∧
    (authTopStrip nd).1 % 2 ^ 64 = q1 * 2 ^ 32 + q0 ∧
    (authTopStrip nd).1 / 2 ^ 64 = qHi := by
  intro lo hi xLo xHi D qHi rHi v1 q1 r1 v0 q0
  have h128 : nd.toNat < 2 ^ 128 := lt_of_lt_of_le hnd (by decide)
  have hlo : lo = nd.toNat % 2 ^ 64 := by
    simp [lo, nodeLo0, BitVec.extractLsb'_toNat]
  have hhi : hi = nd.toNat / 2 ^ 64 := by
    simp only [hi, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact h128))
  have hlo_lt : lo < 2 ^ 64 := (nodeLo0 nd).isLt
  have hhi_lt : hi < 2 ^ 64 := (nodeLo1 nd).isLt
  have hDpos : 0 < D := by decide
  have hxLo_lt : xLo < 2 ^ 64 := by
    have h1 : lo / 2 ^ 19 < 2 ^ 45 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo_lt (by decide))
    have h2 : hi % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have h3 : (hi % 2 ^ 19 + 1) * 2 ^ 45 ≤ 2 ^ 19 * 2 ^ 45 := Nat.mul_le_mul_right _ h2
    have h4 : (2 : Nat) ^ 19 * 2 ^ 45 = 2 ^ 64 := by decide
    dsimp only [xLo]; linarith
  have hxHi_lt : xHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
  have hrHi_lt : rHi < D := Nat.mod_lt _ hDpos
  have hr1_lt : r1 < D := Nat.mod_lt _ hDpos
  have hr0_lt : v0 % D < D := Nat.mod_lt _ hDpos
  have hxLo_div : xLo / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hxLo_lt (by decide))
  have hxLo_mod : xLo % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv1_ltD : v1 < D * 2 ^ 32 := by
    have h1 : (rHi + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hrHi_lt
    dsimp only [v1]; linarith
  have hv0_ltD : v0 < D * 2 ^ 32 := by
    have h1 : (r1 + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hr1_lt
    dsimp only [v0]; linarith
  have hv1_64 : v1 < 2 ^ 64 := lt_of_lt_of_le hv1_ltD (by decide)
  have hv0_64 : v0 < 2 ^ 64 := lt_of_lt_of_le hv0_ltD (by decide)
  have hqHi_64 : qHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hxHi_lt
  have hq1_32 : q1 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv1_ltD
  have hq0_32 : q0 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv0_ltD
  have hX : nd.toNat / 2 ^ 19 = xHi * 2 ^ 64 + xLo := by
    have hsplit : nd.toNat = 2 ^ 19 * (xHi * 2 ^ 64 + xLo) + lo % 2 ^ 19 := by
      have hdm := Nat.div_add_mod nd.toNat (2 ^ 64)
      have hdm_lo := Nat.div_add_mod lo (2 ^ 19)
      have hdm_hi := Nat.div_add_mod hi (2 ^ 19)
      have hp1 : (2 : Nat) ^ 64 = 2 ^ 45 * 2 ^ 19 := by decide
      dsimp only [xHi, xLo]
      rw [← hlo, ← hhi] at hdm
      nlinarith
    rw [hsplit, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
  have hQ_eq : (authTopStrip nd).1 = qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0) := by
    have hstrip : (authTopStrip nd).1 = (nd.toNat / 2 ^ 19) / D := by
      unfold authTopStrip
      dsimp only
      rw [Nat.div_div_eq_div_mul]
      rfl
    rw [hstrip, hX]
    have hdm_hi := Nat.div_add_mod xHi D
    have hdm_v1 := Nat.div_add_mod v1 D
    have hdm_v0 := Nat.div_add_mod v0 D
    have hdm_xLo := Nat.div_add_mod xLo (2 ^ 32)
    have hp64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hdecomp : xHi * 2 ^ 64 + xLo = D * (qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0)) + v0 % D := by
      have hv1_def : v1 = rHi * 2 ^ 32 + xLo / 2 ^ 32 := rfl
      have hv0_def : v0 = r1 * 2 ^ 32 + xLo % 2 ^ 32 := rfl
      have hqHi_def : D * qHi + rHi = xHi := hdm_hi
      have hq1_def : D * q1 + r1 = v1 := hdm_v1
      have hq0_def : D * q0 + v0 % D = v0 := hdm_v0
      nlinarith
    rw [hdecomp, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hr0_lt, Nat.add_zero]
  have hlow_lt : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
    have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
    have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    linarith
  refine ⟨hxLo_lt, hxHi_lt, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, ?_, ?_⟩
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlow_lt, Nat.zero_add]

private theorem bv_shl_toNat' (x : Word) (k : Nat) (hk : k < 64) :
    (x <<< k).toNat = (x.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv_shr_toNat' (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem strip_run {im : Image} {pc : Word} (hc : CodeAt im pc stripCode)
    {s : MachineState} (hpc : s.pc = pc) (hx5 : s.getReg .x5 = 0x1000#64)
    {nd : Node} (hnd : InMerkle nd) (hnode : NodeAt s 0x3520#64 nd) :
    ∃ t, Steps im s 25 40 t ∧ t.pc = pc + 100#64 ∧
      W2At t ADDR_CARRY (authTopStrip nd).1 ∧
      MemEqOutside [(0x1090, 0x10a0)] s t := by
  set lo := (nodeLo0 nd).toNat
  set hi := (nodeLo1 nd).toNat
  set xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
  set xHi := hi / 2 ^ 19
  set D : Nat := 556185
  set qHi := xHi / D
  set rHi := xHi % D
  set v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
  set q1 := v1 / D
  set r1 := v1 % D
  set v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
  set q0 := v0 / D
  obtain ⟨hxLo_64, hxHi_64, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, hQ_mod, hQ_div⟩ :=
    strip_div_math nd hnd
  have hDne : (BitVec.ofNat 64 D : Word) ≠ 0#64 := by decide
  have hrHi_64 : rHi < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hr1_64 : r1 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hq1_64 : q1 < 2 ^ 64 := lt_trans hq1_32 (by decide)
  have hq0_64 : q0 < 2 ^ 64 := lt_trans hq0_32 (by decide)
  -- Block 0: instructions 0..10
  have hc0 : CodeAt im pc strip0 := by simpa [strip0] using CodeAt.sub hc 0 11 (by decide)
  have hs0 := symRun_reloc strip0Blk rfl hc0 s hpc (by
    simp only [Result.obligs, strip0Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; try decide)
  set u1 := strip0Blk.res.st.toState s (strip0Blk.res.pc.eval s + (pc - 0x1000#64)) with hu1_def
  have hu1_pc : u1.pc = pc + 44#64 := bv_reloc_pc0 pc 44#64
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x5 : u1.getReg .x5 = 0x1000#64 :=
    (SymState.regsPreserved (clob := [.x6, .x7, .x8, .x9, .x10, .x11]) rfl s _ .x5 (by decide)).trans hx5
  have hxLo_bv : (nodeLo0 nd >>> 19) + (nodeLo1 nd <<< 45) = w xLo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shr_toNat', bv_shl_toNat' _ 45 (by decide), w,
      bv_ofNat_toNat_of_lt hxLo_64, Nat.mod_eq_of_lt hxLo_64]
  have hxHi_bv : nodeLo1 nd >>> 19 = w xHi := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat', w, bv_ofNat_toNat_of_lt hxHi_64]
  have hu1_x7 : u1.getReg .x7 = w xLo := by
    have h0 := hnode.1; have h1 := hnode.2.1
    change s.getMem 0x3520#64 = nodeLo0 nd at h0
    change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h0, h1]
    exact hxLo_bv
  have hu1_x9 : u1.getReg .x9 = w D := rfl
  have hu1_x10 : u1.getReg .x10 = w qHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_divu (nodeLo1 nd >>> 19) (w D) = w qHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hqHi_64]
  have hu1_x11 : u1.getReg .x11 = w rHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_remu (nodeLo1 nd >>> 19) (w D) = w rHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hrHi_64]
  -- Block 1: instructions 11..15
  have hc1 : CodeAt im (pc + 44#64) strip1 := by simpa [strip1] using CodeAt.sub hc 11 5 (by decide)
  have hs1 := symRun_reloc strip1Blk rfl hc1 u1 hu1_pc (by simp [Result.obligs, strip1Blk.res, Oblig.all])
  set u2 := strip1Blk.res.st.toState u1 (strip1Blk.res.pc.eval u1 + ((pc + 44#64) - 0x1000#64)) with hu2_def
  have hu2_pc : u2.pc = pc + 64#64 := by
    simp only [hu2_def, SymState.toState_pc, strip1Blk.res, E.eval]
    exact bv_reloc_off pc 44#64 _ 64#64 rfl
  have hu2_reg : RegsPreserved [.x11, .x12] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hv1_bv : (w rHi <<< 32) + (w xLo >>> 32) = w v1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat',
      bv_ofNat_toNat_of_lt hrHi_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv1_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mod_eq_of_lt hv1_64]
  have hu2_x12 : u2.getReg .x12 = w q1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_divu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w q1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq1_64]
  have hu2_x11 : u2.getReg .x11 = w r1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_remu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w r1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hr1_64]
  have hu2_x5 : u2.getReg .x5 = 0x1000#64 := (hu2_reg .x5 (by decide)).trans hu1_x5
  have hu2_x7 : u2.getReg .x7 = w xLo := (hu2_reg .x7 (by decide)).trans hu1_x7
  have hu2_x9 : u2.getReg .x9 = w D := (hu2_reg .x9 (by decide)).trans hu1_x9
  have hu2_x10 : u2.getReg .x10 = w qHi := (hu2_reg .x10 (by decide)).trans hu1_x10
  -- Block 2: instructions 16..24
  have hc2 : CodeAt im (pc + 64#64) strip2 := by simpa [strip2] using CodeAt.sub hc 16 9 (by decide)
  have hs2 := symRun_reloc strip2Blk rfl hc2 u2 hu2_pc (by
    simp only [Result.obligs, strip2Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_x5]; try decide)
  set u3 := strip2Blk.res.st.toState u2 (strip2Blk.res.pc.eval u2 + ((pc + 64#64) - 0x1000#64)) with hu3_def
  have hu3_pc : u3.pc = pc + 100#64 := by
    simp only [hu3_def, SymState.toState_pc, strip2Blk.res, E.eval]
    exact bv_reloc_off pc 64#64 _ 100#64 rfl
  have hv0_bv : (w r1 <<< 32) + ((w xLo <<< 32) >>> 32) = w v0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat', bv_shl_toNat' _ 32 (by decide),
      bv_ofNat_toNat_of_lt hr1_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv0_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt hv0_64]
  have hq0_bv : rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) = w q0 := by
    rw [hv0_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv0_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq0_64]
  have hQLo_bv : (w q1 <<< 32) + w q0 = BitVec.ofNat 64 (authTopStrip nd).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), w, w,
      bv_ofNat_toNat_of_lt hq1_64, bv_ofNat_toNat_of_lt hq0_64,
      Nat.mod_eq_of_lt hq1_32, BitVec.toNat_ofNat, hQ_mod]
    have hlow : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
      have hq0' : q0 < 2 ^ 32 := hq0_32
      have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
      have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      linarith [hq0']
    exact Nat.mod_eq_of_lt hlow
  have hW2 : W2At u3 ADDR_CARRY (authTopStrip nd).1 := by
    constructor
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x7, hu2_x9, hu2_x11, hu2_x12, ADDR_CARRY]
      change (if (0x1090#64 : Word) = 0x1098#64 then _ else if (0x1090#64 : Word) = 0x1090#64 then
        (w q1 <<< 32) + rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) else _) = _
      rw [if_neg (by decide), if_pos rfl, hq0_bv, hQLo_bv]
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x10, ADDR_CARRY]
      change (if (0x1098#64 : Word) = 0x1098#64 then w qHi else _) = BitVec.ofNat 64 ((authTopStrip nd).1 / 2 ^ 64)
      rw [if_pos rfl, hQ_div]
  have hm : MemEqOutside [(0x1090, 0x10a0)] s u3 := by
    intro a ha
    have hout := ha (0x1090, 0x10a0) List.mem_cons_self
    rw [hu3_def, SymState.toState_getMem, memEval_eq_of_ne]
    · exact (hu2_mem a).trans (hu1_mem a)
    · intro kv hkv heq
      simp only [strip2Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hu2_x5] at heq; subst a; revert hout; decide)
  exact ⟨u3, Steps.of_eq ((hs0.trans hs1).trans hs2)
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res])
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res]), hu3_pc, hW2, hm⟩

/-! ============================================================================
    SECTION 6: Full `plainNo` Conversion & Packing Handoff
    ============================================================================ -/

private theorem wd_lt_512 (gd : GoodDigest) (r : Fin 15) (hr : r.val = 0 ∨ r.val = 1) :
    (gd.ch.wd r).val < 512 := by
  have h := (gd.ch.wd r).isLt
  rcases hr with hr | hr <;> (unfold CodeW.roundN at h; simp [hr] at h; exact h)

private theorem wd_lt_255 (gd : GoodDigest) (r : Fin 15) (hr : 2 ≤ r.val) :
    (gd.ch.wd r).val < 255 := by
  have h := (gd.ch.wd r).isLt
  have heq : CodeW.roundN r.val = 255 := by
    unfold CodeW.roundN
    rw [if_neg (by omega)]
  omega

private theorem mid_iter_run {im : Image}
    (hcLoad : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 177)) midLoad)
    (hcChunks : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 180)) (chunksCode chunksM 180 IDX_SCAN12))
    (hcStore : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 200)) midStoreLoop)
    (hscan : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) scan12Code)
    {s : MachineState} {gd : GoodDigest} {r : Nat} (hlo : 2 ≤ r) (hhi : r < 14)
    (hpc : s.pc = HDR_BASE + BitVec.ofNat 64 (4 * 177))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * r))
    (hx19 : s.getReg .x19 = 0x1570#64)
    (hword : s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = w (gd.ch.wd ⟨r, by omega⟩).val) :
    ∃ t, Steps im s 570 570 t ∧
      t.pc = (if r + 1 = 14 then HDR_BASE + BitVec.ofNat 64 (4 * 203)
              else HDR_BASE + BitVec.ofNat 64 (4 * 177)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * (r + 1)) ∧
      t.getReg .x19 = 0x1570#64 ∧
      t.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) =
        w (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, by omega⟩).val) ∧
      ∀ a : Word, a ≠ BitVec.ofNat 64 (0x1500 + 8 * r) → t.getMem a = s.getMem a := by
  have hk_lt : (gd.ch.wd ⟨r, by omega⟩).val < 255 := wd_lt_255 gd ⟨r, by omega⟩ hlo
  have hacc : accessValid (BitVec.ofNat 64 (0x1500 + 8 * r)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- Load
  have hs0 := symRun_reloc midLoadBlk rfl hcLoad s hpc (by
    simp only [Result.obligs, midLoadBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, BitVec.add_zero]
    exact hacc)
  set u0 := midLoadBlk.res.st.toState s (midLoadBlk.res.pc.eval s + ((HDR_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64))
  have hu0_pc : u0.pc = HDR_BASE + BitVec.ofNat 64 (4 * 180) := by
    simp only [u0, SymState.toState_pc, midLoadBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 177)) _ (BitVec.ofNat 64 (4 * 180)) rfl
  have hu0_reg : RegsPreserved [.x10, .x11, .x13] s u0 := SymState.regsPreserved rfl s _
  have hu0_mem : u0.mem = s.mem := funext fun a => SymState.memEq_of_nil rfl s _ a
  have hu0_10 : u0.getReg .x10 = w (gd.ch.wd ⟨r, by omega⟩).val := by
    simp only [u0, SymState.toState_getReg, midLoadBlk.res, RegFile.get, E.eval, Addr.eval, hx18,
      BitVec.add_zero]
    exact hword
  -- Scan 4 chunks of wtM
  obtain ⟨u1, hs1, hu1_pc, _, hu1_11, _, hu1_reg, hu1_mem⟩ :=
    chunks_run chunksM 180 chunksM_lt (by decide) hcChunks hscan u0 hu0_pc
      ((gd.ch.wd ⟨r, by omega⟩).val, 0, true) (by omega) (by dsimp only; decide) hu0_10 rfl rfl
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * r) :=
    (hu1_reg .x18 (by decide)).trans ((hu0_reg .x18 (by decide)).trans hx18)
  have hu1_19 : u1.getReg .x19 = 0x1570#64 :=
    (hu1_reg .x19 (by decide)).trans ((hu0_reg .x19 (by decide)).trans hx19)
  have hu1_11' : u1.getReg .x11 = w (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, by omega⟩).val) := by
    rw [hu1_11, plainNo_eq_chunksM r _ hlo hhi hk_lt]
  -- Store + increment + branch
  have hu1_pc' : u1.pc = HDR_BASE + BitVec.ofNat 64 (4 * 200) := by
    rw [hu1_pc]; rfl
  have hs2 := symRun_reloc midStoreBlk rfl hcStore u1 hu1_pc' (by
    simp only [Result.obligs, midStoreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_18, BitVec.add_zero]
    exact hacc)
  set t := midStoreBlk.res.st.toState u1 (midStoreBlk.res.pc.eval u1 + ((HDR_BASE + BitVec.ofNat 64 (4 * 200)) - 0x1000#64))
  have hnext18 : BitVec.ofNat 64 (0x1500 + 8 * r) + 8#64 = BitVec.ofNat 64 (0x1500 + 8 * (r + 1)) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have hne_end : (BitVec.ofNat 64 (0x1500 + 8 * (r + 1)) != 0x1570#64) = decide (r + 1 ≠ 14) := by
    by_cases h14 : r + 1 = 14
    · rw [h14]; decide
    · have hne : BitVec.ofNat 64 (0x1500 + 8 * (r + 1)) ≠ 0x1570#64 := by
        intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at this
        change 0x1500 + 8 * (r + 1) = 0x1570 at this
        omega
      simp [h14, bne_iff_ne, hne]
  have ht_pc : t.pc = if r + 1 = 14 then HDR_BASE + BitVec.ofNat 64 (4 * 203)
                      else HDR_BASE + BitVec.ofNat 64 (4 * 177) := by
    simp only [t, SymState.toState_pc, midStoreBlk.res, E.eval, BinOp.eval, CmpOp.eval,
      hu1_18, hu1_19, hnext18, hne_end]
    by_cases h14 : r + 1 = 14
    · simp only [h14, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 200)) _ (BitVec.ofNat 64 (4 * 203)) rfl
    · simp only [h14, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 200)) _ (BitVec.ofNat 64 (4 * 177)) rfl
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * (r + 1)) := by
    simp only [t, SymState.toState_getReg, midStoreBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_18, hnext18]
  have ht19 : t.getReg .x19 = 0x1570#64 :=
    (SymState.regsPreserved (clob := [.x18]) rfl u1 _ .x19 (by decide)).trans hu1_19
  have ht_mem_eq : t.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) =
      w (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, by omega⟩).val) := by
    simp only [t, SymState.toState_getMem, midStoreBlk.res, memEval, Addr.eval, E.eval,
      hu1_18, hu1_11', BitVec.add_zero, ↓reduceIte]
  have ht_mem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (0x1500 + 8 * r) → t.getMem a = s.getMem a := by
    intro a ha
    have h1 : t.getMem a = u1.getMem a := by
      simp only [t, SymState.toState_getMem, midStoreBlk.res, memEval, Addr.eval, E.eval,
        hu1_18, BitVec.add_zero, if_neg ha]
    rw [h1, MachineState.getMem, hu1_mem, hu0_mem]; rfl
  refine ⟨t, Steps.of_eq ((hs0.trans hs1).trans hs2) (by decide) (by decide),
    ht_pc, ht18, ht19, ht_mem_eq, ht_mem_ne⟩

private theorem mid_loop_run {im : Image}
    (hcLoad : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 177)) midLoad)
    (hcChunks : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 180)) (chunksCode chunksM 180 IDX_SCAN12))
    (hcStore : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 200)) midStoreLoop)
    (hscan : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) scan12Code)
    (gd : GoodDigest) (m : Nat) (hm : 1 ≤ m) (hle : m ≤ 12) :
    ∀ (s : MachineState),
      let r0 := 14 - m
      s.pc = HDR_BASE + BitVec.ofNat 64 (4 * 177) →
      s.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * r0) →
      s.getReg .x19 = 0x1570#64 →
      (∀ r : Fin 15, r0 ≤ r.val → r.val < 14 →
        s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = w (gd.ch.wd r).val) →
      ∃ t, Steps im s (570 * m) (570 * m) t ∧
        t.pc = HDR_BASE + BitVec.ofNat 64 (4 * 203) ∧
        t.getReg .x18 = 0x1570#64 ∧
        (∀ r : Fin 15, r0 ≤ r.val → r.val < 14 →
          t.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) =
            w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)) ∧
        MemEqOutside [(0x1500 + 8 * r0, 0x1570)] s t := by
  induction m with
  | zero => omega
  | succ k ih =>
    intro s r0 hpc hx18 hx19 hwords
    have hr0_lo : 2 ≤ r0 := by omega
    have hr0_hi : r0 < 14 := by omega
    obtain ⟨u, hu_st, hu_pc, hu18, hu19, hu_eq, hu_ne⟩ :=
      mid_iter_run hcLoad hcChunks hcStore hscan hr0_lo hr0_hi hpc hx18 hx19
        (hwords ⟨r0, by omega⟩ le_rfl hr0_hi)
    by_cases hk : k = 0
    · subst hk
      have hr0_13 : r0 = 13 := rfl
      simp only [hr0_13, ↓reduceIte] at hu_pc
      refine ⟨u, by simpa using hu_st, hu_pc, by simpa [hr0_13] using hu18, ?_, ?_⟩
      · intro r hrlo hrhi
        have hreq : r = ⟨r0, by omega⟩ := Fin.ext (by dsimp only [r0] at hrlo ⊢; omega)
        rw [hreq]
        exact hu_eq
      · intro a ha
        have hout := ha (0x1500 + 8 * r0, 0x1570) List.mem_cons_self
        apply hu_ne
        intro heq; subst a
        rw [bv_ofNat_toNat_of_lt (by omega)] at hout
        omega
    · have hk1 : 1 ≤ k := by omega
      have hne14 : r0 + 1 ≠ 14 := by omega
      rw [if_neg hne14] at hu_pc
      have hr_next : 14 - k = r0 + 1 := by omega
      obtain ⟨t, ht_st, ht_pc, ht18, ht_words, ht_frame⟩ :=
        ih hk1 (by omega) u hu_pc (by simpa [hr_next] using hu18) hu19 (by
          intro r hrlo hrhi
          have hne : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ BitVec.ofNat 64 (0x1500 + 8 * r0) := by
            intro heq
            have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
            omega
          rw [hu_ne _ hne]
          exact hwords r (by omega) hrhi)
      refine ⟨t, by simpa [show 570 + 570 * k = 570 * (k + 1) by omega] using hu_st.trans ht_st,
        ht_pc, ht18, ?_, ?_⟩
      · intro r hrlo hrhi
        by_cases heq : r.val = r0
        · have hr_fin : r = ⟨r0, by omega⟩ := Fin.ext heq
          rw [hr_fin]
          rw [ht_frame _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hu_eq
        · exact ht_words r (by omega) hrhi
      · intro a ha
        have hout := ha (0x1500 + 8 * r0, 0x1570) List.mem_cons_self
        have h1 : t.getMem a = u.getMem a := ht_frame a (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          omega)
        rw [h1]
        apply hu_ne
        intro heq; subst a
        rw [bv_ofNat_toNat_of_lt (by omega)] at hout
        omega

/-- Convert all 15 words at `0x1500..0x1578` from `(gd.ch.wd r).val` to `CodeW.Dig.plainNo r (gd.ch.wd r).val`,
    set `sp = 0xfa0000`, set `x1 = HDR_BASE + 4*260`, and jump to `0x7174`. -/
theorem plain_and_call_run {im : Image} (hc : CodeAt im HDR_BASE headerCodeImpl)
    {s : MachineState} {gd : GoodDigest}
    (hpc : s.pc = HDR_BASE + BitVec.ofNat 64 (4 * 31))
    (hwords : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = w (gd.ch.wd r).val) :
    ∃ t, Steps im s 12075 12075 t ∧
      t.pc = 0x7174#64 ∧
      t.getReg .x1 = HDR_BASE + BitVec.ofNat 64 (4 * 260) ∧
      t.getReg .x2 = 0xfa0000#64 ∧
      (∀ r : Fin 15, t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) =
        w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)) ∧
      MemEqOutside [(0x1500, 0x1578)] s t := by
  -- Extract all sub-code placements from `hc`
  have hsub (idx len : Nat) (h : idx + len ≤ 278) :
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * idx)) ((headerCodeImpl.drop idx).take len) :=
    CodeAt.sub hc idx len (by rw [headerCodeImpl_len]; exact h)
  -- Helper to split headerCodeImpl sequentially without unfolding chunks
  have hsplit : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 31)) r0Init ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 35)) (chunksCode chunks0 35 IDX_SCAN12) ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 95)) r0StoreR1Init ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 99)) (chunksCode chunks1 99 IDX_SCAN12) ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 174)) r1StoreMidInit ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 177)) midLoad ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 180)) (chunksCode chunksM 180 IDX_SCAN12) ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 200)) midStoreLoop ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 203)) r14Init ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 206)) (chunksCode chunks14 206 IDX_SCAN12) ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 256)) finishPre3 ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 259)) [W_JALR_RA_X5] ∧
      CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * IDX_SCAN12)) scan12Code := by
    have h' : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 0)) headerCodeImpl := by simpa using hc
    unfold headerCodeImpl at h'
    simp only [List.append_assoc] at h'
    have p1 := RvsPackP.CodeAt.append_right (a := saltCode) h'
    rw [show saltCode.length = 6 from rfl, RvsPackP.pc_add_off] at p1
    have p2 := RvsPackP.CodeAt.append_right (a := stripCode) p1
    rw [show stripCode.length = 25 from rfl, RvsPackP.pc_add_off] at p2
    have c_r0Init := RvsPackP.CodeAt.append_left p2
    have p3 := RvsPackP.CodeAt.append_right (a := r0Init) p2
    rw [show r0Init.length = 4 from rfl, RvsPackP.pc_add_off] at p3
    have c_r0Ch := RvsPackP.CodeAt.append_left p3
    have p4 := RvsPackP.CodeAt.append_right (a := chunksCode chunks0 35 IDX_SCAN12) p3
    rw [chunksCode_len, show chunks0.length = 12 from rfl, RvsPackP.pc_add_off] at p4
    have c_r0St := RvsPackP.CodeAt.append_left p4
    have p5 := RvsPackP.CodeAt.append_right (a := r0StoreR1Init) p4
    rw [show r0StoreR1Init.length = 4 from rfl, RvsPackP.pc_add_off] at p5
    have c_r1Ch := RvsPackP.CodeAt.append_left p5
    have p6 := RvsPackP.CodeAt.append_right (a := chunksCode chunks1 99 IDX_SCAN12) p5
    rw [chunksCode_len, show chunks1.length = 15 from rfl, RvsPackP.pc_add_off] at p6
    have c_r1St := RvsPackP.CodeAt.append_left p6
    have p7 := RvsPackP.CodeAt.append_right (a := r1StoreMidInit) p6
    rw [show r1StoreMidInit.length = 3 from rfl, RvsPackP.pc_add_off] at p7
    have c_mLd := RvsPackP.CodeAt.append_left p7
    have p8 := RvsPackP.CodeAt.append_right (a := midLoad) p7
    rw [show midLoad.length = 3 from rfl, RvsPackP.pc_add_off] at p8
    have c_mCh := RvsPackP.CodeAt.append_left p8
    have p9 := RvsPackP.CodeAt.append_right (a := chunksCode chunksM 180 IDX_SCAN12) p8
    rw [chunksCode_len, show chunksM.length = 4 from rfl, RvsPackP.pc_add_off] at p9
    have c_mSt := RvsPackP.CodeAt.append_left p9
    have p10 := RvsPackP.CodeAt.append_right (a := midStoreLoop) p9
    rw [show midStoreLoop.length = 3 from rfl, RvsPackP.pc_add_off] at p10
    have c_r14In := RvsPackP.CodeAt.append_left p10
    have p11 := RvsPackP.CodeAt.append_right (a := r14Init) p10
    rw [show r14Init.length = 3 from rfl, RvsPackP.pc_add_off] at p11
    have c_r14Ch := RvsPackP.CodeAt.append_left p11
    have p12 := RvsPackP.CodeAt.append_right (a := chunksCode chunks14 206 IDX_SCAN12) p11
    rw [chunksCode_len, show chunks14.length = 10 from rfl, RvsPackP.pc_add_off] at p12
    have c_fin := RvsPackP.CodeAt.append_left p12
    have c_scan := RvsPackP.CodeAt.append_right (a := finishCode) p12
    rw [show finishCode.length = 7 from rfl, RvsPackP.pc_add_off] at c_scan
    unfold finishCode at c_fin
    simp only [List.append_assoc] at c_fin
    have c_finPre := RvsPackP.CodeAt.append_left c_fin
    have c_finRest := RvsPackP.CodeAt.append_right (a := finishPre3) c_fin
    rw [show finishPre3.length = 3 from rfl, RvsPackP.pc_add_off] at c_finRest
    have c_jalr := RvsPackP.CodeAt.append_left c_finRest
    exact ⟨c_r0Init, c_r0Ch, c_r0St, c_r1Ch, c_r1St, c_mLd, c_mCh, c_mSt, c_r14In, c_r14Ch,
      c_finPre, c_jalr, c_scan⟩
  obtain ⟨c_r0Init, c_r0Ch, c_r0St, c_r1Ch, c_r1St, c_mLd, c_mCh, c_mSt, c_r14In, c_r14Ch,
    c_finPre, c_jalr, c_scan⟩ := hsplit
  have haddr_eq (r : Nat) : ADDR_BGS_RK + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1500 + 8 * r) :=
    bv_ofNat_add 0x1500 (8 * r)
  -- r = 0: init (4) + chunks0 (12*141 = 1692)
  have hs0 := symRun_reloc r0InitBlk rfl c_r0Init s hpc (by
    simp only [Result.obligs, r0InitBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; try decide)
  set s1 := r0InitBlk.res.st.toState s (r0InitBlk.res.pc.eval s + ((HDR_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64))
  have hs1_pc : s1.pc = HDR_BASE + BitVec.ofNat 64 (4 * 35) := by
    simp only [s1, SymState.toState_pc, r0InitBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 31)) _ (BitVec.ofNat 64 (4 * 35)) rfl
  have hs1_mem : s1.mem = s.mem := funext fun a => SymState.memEq_of_nil rfl s _ a
  have hs1_18 : s1.getReg .x18 = 0x1000#64 := rfl
  have hs1_10 : s1.getReg .x10 = w (gd.ch.wd ⟨0, by decide⟩).val := by
    have h0 := hwords ⟨0, by decide⟩
    rw [haddr_eq] at h0
    simpa [s1, SymState.toState_getReg, r0InitBlk.res, RegFile.get, E.eval, Addr.eval] using h0
  have hk0 : (gd.ch.wd ⟨0, by decide⟩).val < 512 := wd_lt_512 gd ⟨0, by decide⟩ (.inl rfl)
  obtain ⟨s2, hs2_st, hs2_pc, _, hs2_11, _, hs2_reg, hs2_mem⟩ :=
    chunks_run chunks0 35 chunks0_lt (by decide) c_r0Ch c_scan s1 hs1_pc
      ((gd.ch.wd ⟨0, by decide⟩).val, 0, true) (by omega) (by dsimp only; decide) hs1_10 rfl rfl
  have hs2_18 : s2.getReg .x18 = 0x1000#64 := (hs2_reg .x18 (by decide)).trans hs1_18
  have hs2_11' : s2.getReg .x11 = w (CodeW.Dig.plainNo 0 (gd.ch.wd ⟨0, by decide⟩).val) := by
    rw [hs2_11, plainNo_eq_chunks0 _ hk0]
  -- r = 0 store + r = 1 init (4) + chunks1 (15*141 = 2115)
  have hs2_pc' : s2.pc = HDR_BASE + BitVec.ofNat 64 (4 * 95) := by rw [hs2_pc]; rfl
  have hs3_st := symRun_reloc r0StoreBlk rfl c_r0St s2 hs2_pc' (by
    simp only [Result.obligs, r0StoreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_18]; try decide)
  set s3 := r0StoreBlk.res.st.toState s2 (r0StoreBlk.res.pc.eval s2 + ((HDR_BASE + BitVec.ofNat 64 (4 * 95)) - 0x1000#64))
  have hs3_pc : s3.pc = HDR_BASE + BitVec.ofNat 64 (4 * 99) := by
    simp only [s3, SymState.toState_pc, r0StoreBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 95)) _ (BitVec.ofNat 64 (4 * 99)) rfl
  have hs3_18 : s3.getReg .x18 = 0x1000#64 :=
    (SymState.regsPreserved (clob := [.x10, .x11, .x13]) rfl s2 _ .x18 (by decide)).trans hs2_18
  have hs3_w0 : s3.getMem 0x1500#64 = w (CodeW.Dig.plainNo 0 (gd.ch.wd ⟨0, by decide⟩).val) := by
    simp only [s3, SymState.toState_getMem, r0StoreBlk.res, memEval, Addr.eval, E.eval, hs2_18, hs2_11']
    rfl
  have hs3_mem_ne : ∀ a : Word, a ≠ 0x1500#64 → s3.getMem a = s.getMem a := by
    intro a ha
    have h1 : s3.getMem a = s2.getMem a := by
      simp only [s3, SymState.toState_getMem, r0StoreBlk.res, memEval, Addr.eval, E.eval, hs2_18]
      exact if_neg ha
    rw [h1, MachineState.getMem, hs2_mem, hs1_mem]; rfl
  have hs3_10 : s3.getReg .x10 = w (gd.ch.wd ⟨1, by decide⟩).val := by
    have h1 := hwords ⟨1, by decide⟩
    rw [haddr_eq] at h1
    simp only [s3, SymState.toState_getReg, r0StoreBlk.res, RegFile.get, E.eval, Addr.eval,
      memEval, hs2_18]
    have hm : s2.getMem 0x1508#64 = s.getMem 0x1508#64 := by
      rw [MachineState.getMem, hs2_mem, hs1_mem]; rfl
    change (if (0x1508#64 : Word) = 0x1500#64 then s2.getReg .x11 else s2.getMem 0x1508#64) = _
    rw [if_neg (by decide), hm]
    exact h1
  have hk1 : (gd.ch.wd ⟨1, by decide⟩).val < 512 := wd_lt_512 gd ⟨1, by decide⟩ (.inr rfl)
  obtain ⟨s4, hs4_st, hs4_pc, _, hs4_11, _, hs4_reg, hs4_mem⟩ :=
    chunks_run chunks1 99 chunks1_lt (by decide) c_r1Ch c_scan s3 hs3_pc
      ((gd.ch.wd ⟨1, by decide⟩).val, 0, true) (by omega) (by dsimp only; decide) hs3_10 rfl rfl
  have hs4_18 : s4.getReg .x18 = 0x1000#64 := (hs4_reg .x18 (by decide)).trans hs3_18
  have hs4_11' : s4.getReg .x11 = w (CodeW.Dig.plainNo 1 (gd.ch.wd ⟨1, by decide⟩).val) := by
    rw [hs4_11, plainNo_eq_chunks1 _ hk1]
  -- r = 1 store + mid init (3)
  have hs4_pc' : s4.pc = HDR_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs4_pc]; rfl
  have hs5_st := symRun_reloc r1StoreBlk rfl c_r1St s4 hs4_pc' (by
    simp only [Result.obligs, r1StoreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_18]; try decide)
  set s5 := r1StoreBlk.res.st.toState s4 (r1StoreBlk.res.pc.eval s4 + ((HDR_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64))
  have hs5_pc : s5.pc = HDR_BASE + BitVec.ofNat 64 (4 * 177) := by
    simp only [s5, SymState.toState_pc, r1StoreBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 174)) _ (BitVec.ofNat 64 (4 * 177)) rfl
  have hs5_18 : s5.getReg .x18 = 0x1510#64 := by
    simp only [s5, SymState.toState_getReg, r1StoreBlk.res, RegFile.get, E.eval, BinOp.eval, hs4_18]; rfl
  have hs5_19 : s5.getReg .x19 = 0x1570#64 := by
    simp only [s5, SymState.toState_getReg, r1StoreBlk.res, RegFile.get, E.eval, BinOp.eval, hs4_18]; rfl
  have hs5_w1 : s5.getMem 0x1508#64 = w (CodeW.Dig.plainNo 1 (gd.ch.wd ⟨1, by decide⟩).val) := by
    simp only [s5, SymState.toState_getMem, r1StoreBlk.res, memEval, Addr.eval, E.eval, hs4_18, hs4_11']
    rfl
  have hs5_mem_ne : ∀ a : Word, a ≠ 0x1508#64 → s5.getMem a = s3.getMem a := by
    intro a ha
    have h1 : s5.getMem a = s4.getMem a := by
      simp only [s5, SymState.toState_getMem, r1StoreBlk.res, memEval, Addr.eval, E.eval, hs4_18]
      exact if_neg ha
    rw [h1, MachineState.getMem, hs4_mem]; rfl
  have hs5_w0 : s5.getMem 0x1500#64 = w (CodeW.Dig.plainNo 0 (gd.ch.wd ⟨0, by decide⟩).val) :=
    (hs5_mem_ne 0x1500#64 (by decide)).trans hs3_w0
  -- r = 2..13 loop (12 * 570 = 6840)
  obtain ⟨s6, hs6_st, hs6_pc, hs6_18, hs6_mid, hs6_frame⟩ :=
    mid_loop_run c_mLd c_mCh c_mSt c_scan gd 12 (by decide) le_rfl s5 hs5_pc hs5_18 hs5_19 (by
      intro r hrlo hrhi
      have hne0 : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ 0x1500#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; change 0x1500 + 8 * r.val = 0x1500 at this; omega
      have hne1 : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ 0x1508#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; change 0x1500 + 8 * r.val = 0x1508 at this; omega
      rw [hs5_mem_ne _ hne1, hs3_mem_ne _ hne0, ← haddr_eq]
      exact hwords r)
  -- r = 14: init (3) + chunks14 (10*141 = 1410)
  have hs7_st := symRun_reloc r14InitBlk rfl c_r14In s6 hs6_pc (by
    simp only [Result.obligs, r14InitBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs6_18, BitVec.add_zero]; try decide)
  set s7 := r14InitBlk.res.st.toState s6 (r14InitBlk.res.pc.eval s6 + ((HDR_BASE + BitVec.ofNat 64 (4 * 203)) - 0x1000#64))
  have hs7_pc : s7.pc = HDR_BASE + BitVec.ofNat 64 (4 * 206) := by
    simp only [s7, SymState.toState_pc, r14InitBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 203)) _ (BitVec.ofNat 64 (4 * 206)) rfl
  have hs7_18 : s7.getReg .x18 = 0x1570#64 :=
    (SymState.regsPreserved (clob := [.x10, .x11, .x13]) rfl s6 _ .x18 (by decide)).trans hs6_18
  have hs7_mem : s7.mem = s6.mem := funext fun a => SymState.memEq_of_nil rfl s6 _ a
  have hs7_10 : s7.getReg .x10 = w (gd.ch.wd ⟨14, by decide⟩).val := by
    have h14 := hwords ⟨14, by decide⟩
    rw [haddr_eq] at h14
    have h6 : s6.getMem 0x1570#64 = s5.getMem 0x1570#64 :=
      hs6_frame 0x1570#64 (by simp)
    simp only [s7, SymState.toState_getReg, r14InitBlk.res, RegFile.get, E.eval, Addr.eval, hs6_18,
      BitVec.add_zero]
    rw [h6, hs5_mem_ne 0x1570#64 (by decide), hs3_mem_ne 0x1570#64 (by decide)]
    exact h14
  have hk14 : (gd.ch.wd ⟨14, by decide⟩).val < 255 := wd_lt_255 gd ⟨14, by decide⟩ (by decide)
  obtain ⟨s8, hs8_st, hs8_pc, _, hs8_11, _, hs8_reg, hs8_mem⟩ :=
    chunks_run chunks14 206 chunks14_lt (by decide) c_r14Ch c_scan s7 hs7_pc
      ((gd.ch.wd ⟨14, by decide⟩).val, 0, true) (by omega) (by dsimp only; decide) hs7_10 rfl rfl
  have hs8_18 : s8.getReg .x18 = 0x1570#64 := (hs8_reg .x18 (by decide)).trans hs7_18
  have hs8_11' : s8.getReg .x11 = w (CodeW.Dig.plainNo 14 (gd.ch.wd ⟨14, by decide⟩).val) := by
    rw [hs8_11, plainNo_eq_chunks14 _ hk14]
  -- Store r = 14 + set sp = 0xfa0000 + set x5 = 0x7000 (3) + jalr x1, x5, 372 (1)
  have hs8_pc' : s8.pc = HDR_BASE + BitVec.ofNat 64 (4 * 256) := by rw [hs8_pc]; rfl
  have hs9_st := symRun_reloc finishPre3Blk rfl c_finPre s8 hs8_pc' (by
    simp only [Result.obligs, finishPre3Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8_18, BitVec.add_zero]; try decide)
  set s9 := finishPre3Blk.res.st.toState s8 (finishPre3Blk.res.pc.eval s8 + ((HDR_BASE + BitVec.ofNat 64 (4 * 256)) - 0x1000#64))
  have hs9_pc : s9.pc = HDR_BASE + BitVec.ofNat 64 (4 * 259) := by
    simp only [s9, SymState.toState_pc, finishPre3Blk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 256)) _ (BitVec.ofNat 64 (4 * 259)) rfl
  have hs9_x2 : s9.getReg .x2 = 0xfa0000#64 := rfl
  have hs9_x5 : s9.getReg .x5 = 0x7000#64 := rfl
  have hs9_w14 : s9.getMem 0x1570#64 = w (CodeW.Dig.plainNo 14 (gd.ch.wd ⟨14, by decide⟩).val) := by
    simp only [s9, SymState.toState_getMem, finishPre3Blk.res, memEval, Addr.eval, E.eval, hs8_18, hs8_11',
      BitVec.add_zero, ↓reduceIte]
  have hs9_mem_ne : ∀ a : Word, a ≠ 0x1570#64 → s9.getMem a = s6.getMem a := by
    intro a ha
    have h1 : s9.getMem a = s8.getMem a := by
      simp only [s9, SymState.toState_getMem, finishPre3Blk.res, memEval, Addr.eval, E.eval,
        hs8_18, BitVec.add_zero, if_neg ha]
    rw [h1, MachineState.getMem, hs8_mem, hs7_mem]; rfl
  have hs10_st := step_jalr_ra_x5 c_jalr s9 hs9_pc
  set t := (s9.setReg .x1 (HDR_BASE + BitVec.ofNat 64 (4 * 259) + 4#64)).setPC ((s9.getReg .x5 + signExtend12 372#12) &&& ~~~1#64)
  have ht_pc : t.pc = 0x7174#64 := by
    change ((s9.getReg .x5 + signExtend12 372#12) &&& ~~~1#64) = 0x7174#64
    rw [hs9_x5]; rfl
  have ht_x1 : t.getReg .x1 = HDR_BASE + BitVec.ofNat 64 (4 * 260) := by
    change HDR_BASE + BitVec.ofNat 64 (4 * 259) + 4#64 = _
    exact RvsPackP.pc_add4 HDR_BASE 259
  have ht_x2 : t.getReg .x2 = 0xfa0000#64 := hs9_x2
  have ht_mem : ∀ a, t.getMem a = s9.getMem a := fun _ => rfl
  have ht_words : ∀ r : Fin 15, t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) =
      w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val) := by
    intro r
    rw [ht_mem, haddr_eq]
    rcases r with ⟨rv, hrv⟩
    dsimp only
    by_cases h0 : rv = 0
    · subst h0
      rw [hs9_mem_ne 0x1500#64 (by decide), hs6_frame 0x1500#64 (by simp)]
      exact hs5_w0
    · by_cases h1 : rv = 1
      · subst h1
        rw [hs9_mem_ne 0x1508#64 (by decide), hs6_frame 0x1508#64 (by simp)]
        exact hs5_w1
      · by_cases h14 : rv = 14
        · subst h14; exact hs9_w14
        · have hne : BitVec.ofNat 64 (0x1500 + 8 * rv) ≠ 0x1570#64 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega)] at this
            change 0x1500 + 8 * rv = 0x1570 at this; omega
          rw [hs9_mem_ne _ hne]
          exact hs6_mid ⟨rv, hrv⟩ (by dsimp only; omega) (by dsimp only; omega)
  have ht_frame : MemEqOutside [(0x1500, 0x1578)] s t := by
    intro a ha
    have hout := ha (0x1500, 0x1578) List.mem_cons_self
    have hne14 : a ≠ 0x1570#64 := by rintro rfl; revert hout; decide
    have hne1 : a ≠ 0x1508#64 := by rintro rfl; revert hout; decide
    have hne0 : a ≠ 0x1500#64 := by rintro rfl; revert hout; decide
    rw [ht_mem, hs9_mem_ne a hne14, hs6_frame a (by simp; omega), hs5_mem_ne a hne1, hs3_mem_ne a hne0]
  have hsteps_all : Steps im s 12075 12075 t :=
    Steps.of_eq (((((((((hs0.trans hs2_st).trans hs3_st).trans hs4_st).trans hs5_st).trans hs6_st).trans hs7_st).trans hs8_st).trans hs9_st).trans hs10_st)
      (by decide) (by decide)
  exact ⟨t, hsteps_all, ht_pc, ht_x1, ht_x2, ht_words, ht_frame⟩

theorem halt_tail_run {im : Image} (hc : CodeAt im HDR_BASE headerCodeImpl)
    {u : MachineState} (hpc : u.pc = HDR_BASE + BitVec.ofNat 64 (4 * 260)) :
    ∃ t, Steps im u 2 2 t ∧
      fetch im t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      t.mem = u.mem := by
  have hfin : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 256)) finishCode := by
    have h' : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 0)) headerCodeImpl := by simpa using hc
    unfold headerCodeImpl at h'
    simp only [List.append_assoc] at h'
    have hsub := CodeAt.sub hc 256 7 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 256).take 7 = finishCode := by
      unfold headerCodeImpl
      simp only [List.append_assoc]
      have hlen : (saltCode ++ stripCode ++ r0Init ++ chunksCode chunks0 35 IDX_SCAN12 ++
          r0StoreR1Init ++ chunksCode chunks1 99 IDX_SCAN12 ++ r1StoreMidInit ++
          midLoad ++ chunksCode chunksM 180 IDX_SCAN12 ++ midStoreLoop ++
          r14Init ++ chunksCode chunks14 206 IDX_SCAN12).length = 256 := by
        simp only [List.length_append, chunksCode_len,
          show saltCode.length = 6 from rfl, show stripCode.length = 25 from rfl,
          show r0Init.length = 4 from rfl, show chunks0.length = 12 from rfl,
          show r0StoreR1Init.length = 4 from rfl, show chunks1.length = 15 from rfl,
          show r1StoreMidInit.length = 3 from rfl, show midLoad.length = 3 from rfl,
          show chunksM.length = 4 from rfl, show midStoreLoop.length = 3 from rfl,
          show r14Init.length = 3 from rfl, show chunks14.length = 10 from rfl]
      rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
        ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
        ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
      rw [← hlen, List.drop_left, List.take_left' (show finishCode.length = 7 from rfl)]
    rwa [heq] at hsub
  have hcPrep : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 260)) haltPrep := by
    have h := CodeAt.sub hfin 4 2 (by decide)
    rw [RvsPackP.pc_add_off] at h
    exact h
  have hcEcall : CodeAt im (HDR_BASE + BitVec.ofNat 64 (4 * 262)) [0x00000073#32] := by
    have h := CodeAt.sub hfin 6 1 (by decide)
    rw [RvsPackP.pc_add_off] at h
    exact h
  have hst := symRun_reloc haltPrepBlk rfl hcPrep u hpc (by simp [Result.obligs, haltPrepBlk.res, Oblig.all])
  set t := haltPrepBlk.res.st.toState u (haltPrepBlk.res.pc.eval u + ((HDR_BASE + BitVec.ofNat 64 (4 * 260)) - 0x1000#64))
  have ht_pc : t.pc = HDR_BASE + BitVec.ofNat 64 (4 * 262) := by
    simp only [t, SymState.toState_pc, haltPrepBlk.res, E.eval]
    exact bv_reloc_off HDR_BASE (BitVec.ofNat 64 (4 * 260)) _ (BitVec.ofNat 64 (4 * 262)) rfl
  have hf : fetch im t = some (.base .ECALL) :=
    (hcEcall.fetch t ht_pc).trans decode_ecall
  exact ⟨t, hst, hf, rfl, rfl, funext fun a => SymState.memEq_of_nil rfl u _ a⟩

end RvsHeaderP

/-! ============================================================================
    SECTION 7: Required Exports (`headerCode`, `header_fits`, `header_run`)
    ============================================================================ -/

def headerCode : List (BitVec 32) := RvsHeaderP.headerCodeImpl

theorem header_fits : headerCode.length ≤ 278 := by
  rw [headerCode, RvsHeaderP.headerCodeImpl_len]

theorem header_run {im : Image} (hc : CodeAt im 0x6d1c headerCode) : HeaderSpec im := by
  intro hfields hpack s gd f os x fuel i j hpc hro hspill hdig hlim hfts hlayers
  have hc' : CodeAt im RvsHeaderP.HDR_BASE RvsHeaderP.headerCodeImpl := hc
  -- Split saltCode and stripCode from headerCode
  have hcSalt : CodeAt im 0x6d1c#64 RvsHeaderP.saltCode := by
    unfold RvsHeaderP.headerCodeImpl at hc'
    simp only [List.append_assoc] at hc'
    exact RvsPackP.CodeAt.append_left hc'
  have hcStrip : CodeAt im (0x6d1c#64 + 24#64) RvsHeaderP.stripCode := by
    unfold RvsHeaderP.headerCodeImpl at hc'
    simp only [List.append_assoc] at hc'
    have h := RvsPackP.CodeAt.append_right (a := RvsHeaderP.saltCode) hc'
    rw [show RvsHeaderP.saltCode.length = 6 from rfl] at h
    exact RvsPackP.CodeAt.append_left h
  -- Step 1: Restore salt into ADDR_R97
  obtain ⟨s1, hs1, hs1_pc, hs1_x5, hs1_r0, hs1_r1, hs1_fr⟩ :=
    RvsHeaderP.salt_run hcSalt hpc hspill
  -- Step 2: Strip top sibling from slot 36 into ADDR_CARRY
  obtain ⟨htop_node, htop_merkle⟩ := RvsHeaderP.top_slot_of_layers hlim hlayers
  have htop_node1 : NodeAt s1 0x3520#64 ((os 3).path.getLastD 0) :=
    ⟨(hs1_fr _ (by simp)).trans htop_node.1,
     (hs1_fr _ (by simp)).trans htop_node.2.1,
     (hs1_fr _ (by simp)).trans htop_node.2.2⟩
  obtain ⟨s2, hs2, hs2_pc, hs2_carry, hs2_fr⟩ :=
    RvsHeaderP.strip_run hcStrip hs1_pc hs1_x5 htop_merkle htop_node1
  -- Step 3: Convert ADDR_BGS_RK (15 words), set sp = 0xfa0000, call pack at 0x7174
  have hs2_pc' : s2.pc = RvsHeaderP.HDR_BASE + BitVec.ofNat 64 (4 * 31) := by
    rw [hs2_pc]; rfl
  have hs2_words : ∀ r : Fin 15, s2.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = w (gd.ch.wd r).val := by
    intro r
    have ha : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)).toNat = 0x1500 + 8 * r.val := by
      rw [show (ADDR_BGS_RK : Word) = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    rw [hs2_fr _ (by simp [ha]; omega), hs1_fr _ (by simp [ha]; omega)]
    exact hdig.words r
  obtain ⟨s3, hs3, hs3_pc, hs3_x1, hs3_x2, hs3_words, hs3_fr⟩ :=
    RvsHeaderP.plain_and_call_run hc' hs2_pc' hs2_words
  -- Combined write frame from `s` to `s3`: `[(0x1060, 0x1070), (0x1090, 0x10a0), (0x1500, 0x1578)]`
  have hfr_all : MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0), (0x1500, 0x1578)] s s3 :=
    across (across hs1_fr hs2_fr) hs3_fr
  have hkeep_ge (a : Word) (ha : 0x1578 ≤ a.toNat) : s3.getMem a = s.getMem a :=
    hfr_all a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl <;> omega)
  have hnode_ge {n : Nat} {y : Node} (hn : 0x1578 ≤ n) (hhi : n + 16 < 2 ^ 64)
      (h : NodeAt s (BitVec.ofNat 64 n) y) : NodeAt s3 (BitVec.ofNat 64 n) y := by
    have h0 : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    have h8 : (BitVec.ofNat 64 n + 8#64).toNat = n + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have h16 : (BitVec.ofNat 64 n + 16#64).toNat = n + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨(hkeep_ge _ (by omega)).trans h.1, (hkeep_ge _ (by omega)).trans h.2.1,
           (hkeep_ge _ (by omega)).trans h.2.2⟩
  -- Transport RodataAt, FtsInMem, LayerInMem, salt, carry, and DigestInMem to `s3`
  have hro3 : Survive.RodataAt s3 := by
    intro idx hidx
    have hlen : verifyData.length = 50032 := verifyData_length
    rw [hlen] at hidx
    refine (hkeep_ge _ ?_).trans (hro idx (by rw [hlen]; exact hidx))
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    unfold RO_FOLD_ODD; omega
  have hfts3 : FtsInMem s3 gd f := by
    have hlg := FtsSignP.uLog_mem gd.pos
    refine ⟨hnode_ge (by decide) (by decide) hfts.guard,
      fun idx hidx => hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hfts.edges idx hidx),
      fun k hk => hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hfts.path k hk),
      ?_⟩
    unfold NonceAt
    exact (hkeep_ge _ (by decide)).trans hfts.nonce
  have hlayers3 : ∀ l < 4, LayerInMem s3 gd.pos l (os l) := by
    intro l hl
    have hl_s := hlayers l hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (hfr_all _ ?_).trans hl_s.ctr
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
        rw [show (ADDR_CTRS : Word) = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      simp [ha]; omega
    · unfold NonceAt
      refine (hkeep_ge _ ?_).trans hl_s.nonce
      rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    · have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hfr_all _ (by simp [ha0]; omega)).trans hl_s.rem.1,
             (hfr_all _ (by simp [ha8]; omega)).trans hl_s.rem.2⟩
    · intro c hc_lt
      have hbound : 1 + htChainOff l + c < 200 := by
        interval_cases l <;> simp only [htL, htChainOff] at hc_lt ⊢ <;> omega
      exact hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hl_s.chains c hc_lt)
    · intro k hk
      have hlg := FtsSignP.uLog_mem gd.pos
      have hbound : laySlot gd.pos l + k < 64 := by
        interval_cases l <;> simp [laySlot, layLen, pathLen, htHeight] at hk ⊢ <;> omega
      exact hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hl_s.path k hk)
  have hs3_r0 : s3.getMem ADDR_R97 = (saltAt (saltSeed x) i).extractLsb' 0 64 := by
    rw [hs3_fr _ (by simp [ADDR_R97]), hs2_fr _ (by simp [ADDR_R97])]
    exact hs1_r0
  have hs3_r1 : s3.getMem (ADDR_R97 + 8#64) =
      ((saltAt (saltSeed x) i).extractLsb' 64 SALT_HI).setWidth 64 := by
    rw [hs3_fr _ (by simp [ADDR_R97]), hs2_fr _ (by simp [ADDR_R97])]
    exact hs1_r1
  have hs3_carry : W2At s3 ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 :=
    ⟨(hs3_fr _ (by simp [ADDR_CARRY])).trans hs2_carry.1,
     (hs3_fr _ (by simp [ADDR_CARRY])).trans hs2_carry.2⟩
  have hdig3 : DigestInMem s3 gd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs3_words⟩
    · exact (hfr_all _ (by simp [ADDR_POS])).trans hdig.pos
    · intro l hl
      have ha : (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)).toNat = 0x10e0 + (8 + 8 * l) := by
        rw [show (ADDR_POS : Word) = BitVec.ofNat 64 0x10e0 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.leaf l hl)
    · exact (hfr_all _ (by simp [ADDR_UINIT])).trans hdig.own0
    · exact (hfr_all _ (by simp [ADDR_UINIT])).trans hdig.uLog
    · intro r hr
      have ha : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1400 + 8 * r := by
        rw [show (ADDR_LEAVES : Word) = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.leaves r hr)
    · intro r hr
      have ha : (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)).toNat = 0x1480 + 8 * r := by
        rw [show (ADDR_OWNERS : Word) = BitVec.ofNat 64 0x1480 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.owners r hr)
  -- Step 4: Invoke `FieldsSpec` and `PackSpec.mkSig_run`
  obtain ⟨henc, hmerkle, hpackmem⟩ :=
    hfields hlim (saltAt_lt (saltSeed x) i) hfts3 hlayers3 hs3_r0 hs3_r1 hs3_carry
  have hsp3 : SFit.stack s3 80 := by
    unfold SFit.stack; rw [hs3_x2]; decide
  obtain ⟨u, kp, cp, hkp, hcp, hpack_steps, hret, hbuf⟩ :=
    hpack.mkSig_run s3 (saltAt (saltSeed x) i) gd f os hs3_pc henc hmerkle hro3 hpackmem hdig3 hsp3
  have hu_pc : u.pc = RvsHeaderP.HDR_BASE + BitVec.ofNat 64 (4 * 260) := by
    rw [hret.1, hs3_x1]
    exact RvsHeaderP.align4_mask 260 (by decide)
  -- Step 5: Execute success HALT continuation (`addi x5, 1; addi x10, 0`) landing on `ecall`
  obtain ⟨t, ht_st, ht_fetch, ht_x5, ht_x10, ht_mem⟩ := RvsHeaderP.halt_tail_run hc' hu_pc
  have hbuf_t : readBuffer t 80 S_BYTES = encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f os) := by
    have hmem_eq : ∀ a, t.getMem a = u.getMem a := fun a => by simp [MachineState.getMem, ht_mem]
    have hrb : readBuffer t 80 S_BYTES = readBuffer u 80 S_BYTES := by
      simp only [readBuffer, MachineState.getByte, hmem_eq]
    rw [hrb]
    exact hbuf
  refine ⟨t, 6 + 25 + 12075 + kp + 2, 6 + 40 + 12075 + cp + 2,
    by omega, by omega,
    (((hs1.trans hs2).trans hs3).trans hpack_steps).trans ht_st,
    ht_fetch, ht_x5, ht_x10, fun sig hsig => Option.some.inj hsig ▸ hbuf_t⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
