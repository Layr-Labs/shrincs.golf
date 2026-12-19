-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the chains block is proved at 0x20f8 (`chains_run_at`, `chains_words`).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the exit jump goes to the header at 0x3dc4.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-! # `chainsCode` at `0x20f8` (Yukon R-e: in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): copy active chains (layers 0..2) and reconstruct T3 points

Copies the selected chain points for layers 0..2 from the active slabs (`SFit.activeBase l`,
24-byte wide entries) and reconstructs layer 3 points from the T3 compact cache
(`0x100000` low 128 bits + `0x6f2780` 1-bit high bitmap) into `slotA 47 .. slotA 132`.
Uses branchless saturating subtraction so even a cached maximal digit on a shortened chain
produces index `0`. Exits via an absolute jump (`lui` + `jalr`) to `0x3dc4`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000

def chainsCode : List (BitVec 32) := [
  -- Layer 0 setup & call copyActive (0..9)
  0x00002537#32, --  0 (0x6bac): lui a0, 0x2
  0x5e050513#32, --  1 (0x6d30): addi a0, a0, 0x5e0       (slotA 47 = 0x25e0)
  0x000285b7#32, --  2 (0x6d34): lui a1, 0x28             (activeBase 0 = 0x28000)
  0x00001637#32, --  3 (0x6d38): lui a2, 0x1
  0x26060613#32, --  4 (0x6d3c): addi a2, a2, 0x260       (ADDR_WOTS_DIGS = 0x1260)
  0x00000693#32, --  5 (0x6d40): addi a3, x0, 0           (c = 0)
  0x01500713#32, --  6 (0x6d44): addi a4, x0, 21          (htL 0)
  0x03600793#32, --  7 (0x6d48): addi a5, x0, 54          (htW 0)
  0x00100813#32, --  8 (0x6d4c): addi a6, x0, 1           (htCut 0)
  0x0e0000ef#32, --  9 (0x6d50): jal x1, +224 (idx 65)
  -- Layer 1 setup & call copyActive (10..17)
  0x0001a2b7#32, -- 10 (0x6d54): lui t0, 0x1a
  0x0482b603#32, -- 11 (0x6d58): ld a2, 0x48(t0)          (Carry.slot 0 = 0x1a048)
  0x00860613#32, -- 12 (0x6d5c): addi a2, a2, 8
  0x00000693#32, -- 13 (0x6d60): addi a3, x0, 0
  0x01600713#32, -- 14 (0x6d64): addi a4, x0, 22          (htL 1)
  0x02b00793#32, -- 15 (0x6d68): addi a5, x0, 43          (htW 1)
  0x00200813#32, -- 16 (0x6d6c): addi a6, x0, 2           (htCut 1)
  0x0c0000ef#32, -- 17 (0x6d70): jal x1, +192 (idx 65)
  -- Layer 2 setup & call copyActive (18..25)
  0x0001a2b7#32, -- 18 (0x6d74): lui t0, 0x1a
  0x0502b603#32, -- 19 (0x6d78): ld a2, 0x50(t0)          (Carry.slot 1 = 0x1a050)
  0x00860613#32, -- 20 (0x6d7c): addi a2, a2, 8
  0x00000693#32, -- 21 (0x6d80): addi a3, x0, 0
  0x01500713#32, -- 22 (0x6d84): addi a4, x0, 21          (htL 2)
  0x03600793#32, -- 23 (0x6d88): addi a5, x0, 54          (htW 2)
  0x00100813#32, -- 24 (0x6d8c): addi a6, x0, 1           (htCut 2)
  0x0a0000ef#32, -- 25 (0x6d90): jal x1, +160 (idx 65)
  -- Layer 3 (T3) setup (26..37)
  0x000012b7#32, -- 26 (0x6d94): lui t0, 0x1
  0x1002b583#32, -- 27 (0x6d98): ld a1, 0x100(t0)         (gd.pos.leafAt 3 at 0x1100)
  0x3b200293#32, -- 28 (0x6d9c): addi t0, x0, 946         (22 * 43)
  0x025585b3#32, -- 29 (0x6da0): mul a1, a1, t0           (lf3 * 946)
  0x0001a2b7#32, -- 30 (0x6da4): lui t0, 0x1a
  0x0582b603#32, -- 31 (0x6da8): ld a2, 0x58(t0)          (Carry.slot 2 = 0x1a058)
  0x00860613#32, -- 32 (0x6dac): addi a2, a2, 8
  0x00000693#32, -- 33 (0x6db0): addi a3, x0, 0
  0x01600713#32, -- 34 (0x6db4): addi a4, x0, 22          (htL 3)
  0x001007b7#32, -- 35 (0x6db8): lui a5, 0x100            (0x100000)
  0x006f2837#32, -- 36 (0x6dbc): lui a6, 0x6f2
  0x78080813#32, -- 37 (0x6dc0): addi a6, a6, 0x780       (SFit.bitmap = 0x6f2780)
  -- T3 loop (38..62)
  0x00063283#32, -- 38 (0x6dc4): ld t0, 0(a2)             (d)
  0x02a00313#32, -- 39 (0x6dc8): addi t1, x0, 42
  0x0062b3b3#32, -- 40 (0x6dcc): sltu t2, t0, t1
  0x407003b3#32, -- 41 (0x6dd0): sub t2, x0, t2
  0x40530333#32, -- 42 (0x6dd4): sub t1, t1, t0
  0x00737333#32, -- 43 (0x6dd8): and t1, t1, t2           (j = satSub 42 d)
  0x00658333#32, -- 44 (0x6ddc): add t1, a1, t1           (idx = chainIdx + j)
  0x00431393#32, -- 45 (0x6de0): slli t2, t1, 4           (16 * idx)
  0x007783b3#32, -- 46 (0x6de4): add t2, a5, t2           (dataAddr idx)
  0x00635293#32, -- 47 (0x6de8): srli t0, t1, 6           (idx / 64)
  0x00329293#32, -- 48 (0x6dec): slli t0, t0, 3           (8 * (idx / 64))
  0x005802b3#32, -- 49 (0x6df0): add t0, a6, t0           (bitAddr idx)
  0x0003be03#32, -- 50 (0x6df4): ld t3, 0(t2)             (lo0)
  0x0083be83#32, -- 51 (0x6df8): ld t4, 8(t2)             (lo1)
  0x0002bf03#32, -- 52 (0x6dfc): ld t5, 0(t0)             (bitmap word)
  0x006f5f33#32, -- 53 (0x6e00): srl t5, t5, t1           (bitmap word >>> (idx % 64))
  0x001f7f13#32, -- 54 (0x6e04): andi t5, t5, 1           (hiBit)
  0x01c53023#32, -- 55 (0x6e08): sd t3, 0(a0)
  0x01d53423#32, -- 56 (0x6e0c): sd t4, 8(a0)
  0x01e53823#32, -- 57 (0x6e10): sd t5, 16(a0)
  0x02b58593#32, -- 58 (0x6e14): addi a1, a1, 43
  0x02050513#32, -- 59 (0x6e18): addi a0, a0, 32
  0x00860613#32, -- 60 (0x6e1c): addi a2, a2, 8
  0x00168693#32, -- 61 (0x6e20): addi a3, a3, 1
  0xfae6e0e3#32, -- 62 (0x6e24): bltu a3, a4, -96 (idx 38)
  -- Absolute exit jump to 0x3dc4 (63..64; Yukon R-d: the moved header)
  0x000042b7#32, -- 63: lui x5, 0x4
  0xdc428067#32, -- 64: jalr x0, x5, -572
  -- copyActive subroutine (65..91)
  0x0106b2b3#32, -- 65 (0x6e30): sltu t0, a3, a6
  0x405782b3#32, -- 66 (0x6e34): sub t0, a5, t0           (width = W - (c < cut))
  0xfff28313#32, -- 67 (0x6e38): addi t1, t0, -1          (top = width - 1)
  0x00063383#32, -- 68 (0x6e3c): ld t2, 0(a2)             (d)
  0x0063be33#32, -- 69 (0x6e40): sltu t3, t2, t1
  0x41c00e33#32, -- 70 (0x6e44): sub t3, x0, t3
  0x40730333#32, -- 71 (0x6e48): sub t1, t1, t2
  0x01c37333#32, -- 72 (0x6e4c): and t1, t1, t3           (j = satSub top d)
  0x00431393#32, -- 73 (0x6e50): slli t2, t1, 4           (16 * j)
  0x00331e13#32, -- 74 (0x6e54): slli t3, t1, 3           (8 * j)
  0x01c383b3#32, -- 75 (0x6e58): add t2, t2, t3           (24 * j)
  0x007583b3#32, -- 76 (0x6e5c): add t2, a1, t2           (src = srcBase + 24 * j)
  0x0003be03#32, -- 77 (0x6e60): ld t3, 0(t2)
  0x0083be83#32, -- 78 (0x6e64): ld t4, 8(t2)
  0x0103bf03#32, -- 79 (0x6e68): ld t5, 16(t2)
  0x01c53023#32, -- 80 (0x6e6c): sd t3, 0(a0)
  0x01d53423#32, -- 81 (0x6e70): sd t4, 8(a0)
  0x01e53823#32, -- 82 (0x6e74): sd t5, 16(a0)
  0x00429393#32, -- 83 (0x6e78): slli t2, t0, 4           (16 * width)
  0x00329e13#32, -- 84 (0x6e7c): slli t3, t0, 3           (8 * width)
  0x01c383b3#32, -- 85 (0x6e80): add t2, t2, t3           (24 * width)
  0x007585b3#32, -- 86 (0x6e84): add a1, a1, t2           (srcBase += 24 * width)
  0x02050513#32, -- 87 (0x6e88): addi a0, a0, 32          (dst += 32)
  0x00860613#32, -- 88 (0x6e8c): addi a2, a2, 8           (digPtr += 8)
  0x00168693#32, -- 89 (0x6e90): addi a3, a3, 1           (c += 1)
  0xf8e6eee3#32, -- 90 (0x6e94): bltu a3, a4, -100 (idx 65)
  0x00008067#32  -- 91 (0x6e98): jalr x0, x1, 0           (ret)
]

theorem chains_fits : chainsCode.length ≤ 92 := by decide

namespace RvsChains
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 nodeHiBit)

abbrev pcC (i : Nat) : Word := 0x20f8#64 + BitVec.ofNat 64 (4 * i)
abbrev cc (i n : Nat) := (chainsCode.drop i).take n

shrincs_block bL0     := symRun {} (cc  0 10) (pcC  0) 10
shrincs_block bL1     := symRun {} (cc 10  8) (pcC 10)  8
shrincs_block bL2     := symRun {} (cc 18  8) (pcC 18)  8
shrincs_block bL3Init := symRun {} (cc 26 12) (pcC 26) 12
shrincs_block bT3A    := symRun {} (cc 38 12) (pcC 38) 12
shrincs_block bT3B    := symRun {} (cc 50 13) (pcC 50) 13
shrincs_block bExit   := symRun {} (cc 63  2) (pcC 63)  2
shrincs_block bActA   := symRun {} (cc 65 12) (pcC 65) 12
shrincs_block bActB   := symRun {} (cc 77 14) (pcC 77) 14

private theorem blk {im : Image} {s : MachineState} {cfg : Config} {i k f : Nat} {r : Result}
    (hr : symRun cfg (cc i k) (pcC i) f = some r)
    (hc : CodeAt im 0x20f8 chainsCode) (hk : i + k ≤ 92) (hpc : s.pc = pcC i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub hc i k hk) s hpc ho

private theorem valid_ofNat {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (w a) 8 = true := by
  apply accessValid_of_nat
  · rw [w, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi
  · rw [w, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8

private theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (w a) (w b) = decide (a < b) := by
  simp only [BitVec.ult, w, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem satSub_bv {T D : Nat} (hT : T < 2 ^ 64) (hD : D < 2 ^ 64) :
    (w T - w D) &&& (0#64 - if BitVec.ult (w D) (w T) then 1 else 0) = w (T - D) := by
  rw [ult_ofNat hD hT]
  by_cases h : D < T
  · rw [decide_eq_true h, if_pos rfl]
    change (w T - w D) &&& BitVec.allOnes 64 = w (T - D)
    rw [BitVec.and_allOnes]
    exact bv_ofNat_sub (by omega) hT
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    simp [show T - D = 0 by omega]

private theorem width_bv {W c cut : Nat} (hW : 1 ≤ W) (hW64 : W < 2 ^ 64)
    (hc : c < 2 ^ 64) (hcut : cut < 2 ^ 64) :
    w W - (if BitVec.ult (w c) (w cut) then 1 else 0) =
      w (W - if c < cut then 1 else 0) := by
  rw [ult_ofNat hc hcut]
  by_cases h : c < cut
  · rw [decide_eq_true h, if_pos rfl, if_pos h]
    exact bv_ofNat_sub hW hW64
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_neg h, Nat.sub_zero]
    simp

private theorem add_neg1_bv {x : Nat} (hx : 1 ≤ x) (hx64 : x < 2 ^ 64) :
    w x + 18446744073709551615#64 = w (x - 1) := by
  have h1 : (18446744073709551615#64 : Word) = -1#64 := rfl
  rw [h1, ← BitVec.sub_eq_add_neg]
  exact bv_ofNat_sub hx hx64

private theorem shl_ofNat {x k : Nat} (h : x * 2 ^ k < 2 ^ 64) :
    w x <<< k = w (x * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)) h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, bv_ofNat_toNat_of_lt hx,
    Nat.mod_eq_of_lt h, bv_ofNat_toNat_of_lt h]

private theorem shr_ofNat {x k : Nat} (hx : x < 2 ^ 64) :
    w x >>> k = w (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hq : x / 2 ^ k < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, w,
    bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hq]

private theorem mul24_bv {x : Nat} (hx : 24 * x < 2 ^ 64) :
    (w x <<< 4) + (w x <<< 3) = w (24 * x) := by
  rw [shl_ofNat (by omega), shl_ofNat (by omega), w, w, w, bv_ofNat_add]
  congr 1; omega

private theorem div64_mul8_bv {x : Nat} (hx : x < 2 ^ 64) :
    (w x >>> 6) <<< 3 = w (8 * (x / 64)) := by
  rw [shr_ofNat hx, shl_ofNat (by omega)]
  congr 1; omega

private theorem hiBit_extract {bw : Word} {idx : Nat} {z : Node}
    (hidx : idx < 2 ^ 64) (hbit : bw.getLsbD (idx % 64) = z.getLsbD 128) :
    (bw >>> ((w idx).toNat % 64)) &&& 1#64 = w (nodeHiBit z) := by
  rw [w, bv_ofNat_toNat_of_lt hidx]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h0 : i = 0
  · subst h0
    rw [Nat.add_zero, hbit]
    unfold nodeHiBit
    cases z.getLsbD 128 <;> decide
  · have h1 : (1#64 : Word).getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      simp only [BitVec.toNat_ofNat]
      have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow h0 (by decide))
      rw [this]; decide
    have h2 : (w (nodeHiBit z)).getLsbD i = false := by
      unfold nodeHiBit
      cases z.getLsbD 128
      · simp only [Bool.false_eq_true, ↓reduceIte, w]; exact BitVec.getLsbD_zero
      · simp only [↓reduceIte, w]; exact h1
    rw [h1, Bool.and_false, h2]

private theorem memEqOutside_of_slot {s t : MachineState} {m lo hi : Nat}
    (hlo : lo ≤ m) (hhi : m < hi) (hhi200 : hi ≤ 200)
    (hmem : ∀ a : Word, a ≠ w (slotA m) → a ≠ w (slotA m + 8) → a ≠ w (slotA m + 16) →
      t.getMem a = s.getMem a) :
    MemEqOutside [(slotA lo, slotA hi)] s t := by
  intro a ha
  have hout := ha _ (List.mem_singleton_self _)
  apply hmem <;> (intro h; subst a; simp only [w, slotA,
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at hout; omega)

private theorem nodeAt_frame_slot {s t : MachineState} {m lo hi : Nat} {nd : Node}
    (hm : m < lo ∨ hi ≤ m) (hm200 : m < 200)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hnd : NodeAt s (w (slotA m)) nd) : NodeAt t (w (slotA m)) nd := by
  refine ⟨(hfr _ ?_).trans hnd.1, (hfr _ ?_).trans hnd.2.1, (hfr _ ?_).trans hnd.2.2⟩
  · intro r hr; rw [List.mem_singleton.mp hr]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)]; omega

private theorem memEqOutside_grow {s t : MachineState} {a b c d : Nat}
    (h1 : c ≤ a) (h2 : b ≤ d) (h : MemEqOutside [(a, b)] s t) :
    MemEqOutside [(c, d)] s t :=
  h.mono fun _ hx _ hr => by
    have := hx _ (List.mem_singleton_self _)
    rw [List.mem_singleton.mp hr]; omega

/-! ### Active-chain copy subroutine (`copyActive`, indices 65..91) -/

private theorem layer_params (l : Fin 3) :
    47 ≤ 1 + htChainOff l ∧ 1 + htChainOff l + htL l ≤ 133 ∧
    htL l ≤ 22 ∧ htW l ≤ 54 ∧ 2 ≤ htW l ∧ htCut l ≤ 2 ∧
    Fold91.Trace.isTop (Winner.layer l) = false ∧
    (Fold91.row91 (Winner.layer l)).size = htL l := by
  fin_cases l <;> decide

private theorem offset_le_count (l : Fin 3) {c : Nat} (hc : c ≤ htL l) :
    Fold91.Trace.offset (Winner.layer l) c ≤ SFit.activeCount l := by
  have hsz := (layer_params l).2.2.2.2.2.2.2
  have hmono := Fold91.Trace.offset_mono (Winner.layer l) (i := c) (j := htL l) hc
  have hcnt := Fold91.Trace.count (Winner.layer l)
  rw [hsz] at hcnt
  exact hmono.trans (le_of_eq hcnt)

private theorem offset_succ_eq (l : Fin 3) (c : Nat) :
    Fold91.Trace.offset (Winner.layer l) (c + 1) =
      Fold91.Trace.offset (Winner.layer l) c + htWidth l c := by
  rw [Fold91.Trace.offset, Nat.add_assoc, Fold91.Trace.width]

private theorem recorded_keep_slot {l : Fin 3} {lf : Nat} {a : Active} {s t : MachineState}
    {lo hi : Nat} (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    Fold91.Trace.Recorded (Winner.layer l) lf a t := by
  obtain ⟨_, _, _, _, _, _, htop, _⟩ := layer_params l
  obtain ⟨hroom, _, htopEnd⟩ := SFit.active_room l l.isLt
  refine ⟨hrec.len, hrec.size, fun c hc j hj => ?_⟩
  have hp := hrec.point c hc j hj
  simp only [Fold91.Trace.Point, htop, Bool.false_eq_true, ↓reduceIte,
    Fold91.Trace.first, Nat.zero_add] at hp ⊢
  change c < htL l at hc
  change j < htWidth l c at hj
  have hoff : Fold91.Trace.offset (Winner.layer l) c + j < SFit.activeCount l := by
    have := offset_le_count l (show c + 1 ≤ htL l by omega)
    rw [offset_succ_eq] at this; omega
  have hbase : 0x28000 ≤ SFit.activeBase l := by fin_cases l <;> decide
  set addr := Fold91.Trace.wide (Winner.layer l) (Fold91.Trace.offset (Winner.layer l) c + j)
  have haddrEq : addr = SFit.activeBase l + 24 * (Fold91.Trace.offset (Winner.layer l) c + j) := rfl
  have haddrLo : 0x28000 ≤ addr := by rw [haddrEq]; omega
  have haddrHi : addr + 24 ≤ 0x3acf0 := by rw [haddrEq]; omega
  refine ⟨(hfr _ ?_).trans hp.1, (hfr _ ?_).trans hp.2.1, (hfr _ ?_).trans hp.2.2⟩
  · intro r hr; rw [List.mem_singleton.mp hr]
    simp only [Fold91.Trace.W, slotA, bv_ofNat_toNat_of_lt (by omega : addr < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr + 8#64 = w (addr + 8) from bv_ofNat_add addr 8]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : addr + 8 < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr + 16#64 = w (addr + 16) from bv_ofNat_add addr 16]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : addr + 16 < 2 ^ 64)]; omega

private theorem copyActive_step {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    (l : Fin 3) {lf c digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word} {s : MachineState}
    (hclt : c < htL l)
    (hpc : s.pc = pcC 65)
    (hr1 : s.getReg .x1 = retPC)
    (h10 : s.getReg .x10 = w (slotA (1 + htChainOff l + c)))
    (h11 : s.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c))
    (h12 : s.getReg .x12 = w (digBase + 8 * c))
    (h13 : s.getReg .x13 = w c)
    (h14 : s.getReg .x14 = w (htL l))
    (h15 : s.getReg .x15 = w (htW l))
    (h16 : s.getReg .x16 = w (htCut l))
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * htL l ≤ MEMORY_BYTES)
    (hdigVal : ds.getD c 0 < htW l ∧ s.getMem (w (digBase + 8 * c)) = w (ds.getD c 0))
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    ∃ t, Steps im s 26 26 t ∧
      t.pc = (if c + 1 < htL l then pcC 65 else pcC 91) ∧
      t.getReg .x1 = retPC ∧
      t.getReg .x10 = w (slotA (1 + htChainOff l + (c + 1))) ∧
      t.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) (c + 1)) ∧
      t.getReg .x12 = w (digBase + 8 * (c + 1)) ∧
      t.getReg .x13 = w (c + 1) ∧
      t.getReg .x14 = w (htL l) ∧
      t.getReg .x15 = w (htW l) ∧
      t.getReg .x16 = w (htCut l) ∧
      MemEqOutside [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + (c + 1)))] s t ∧
      NodeAt t (w (slotA (1 + htChainOff l + c)))
        ((a.getD c []).getD (htWidth l c - 1 - ds.getD c 0) 0) := by
  obtain ⟨hOffLo, hOffHi, hLle, hWle, hWge, hCutLe, htop, _⟩ := layer_params l
  obtain ⟨hroom, hbaseAl, hbaseHi⟩ := SFit.active_room l l.isLt
  have hWval : htWidth l c = htW l - if c < htCut l then 1 else 0 := rfl
  have hWpos : 1 ≤ htWidth l c := by rw [hWval]; split <;> omega
  have hWle' : htWidth l c ≤ 54 := by rw [hWval]; omega
  set d := ds.getD c 0
  set j := htWidth l c - 1 - d
  have hjlt : j < htWidth l c := by omega
  have hoffNext : Fold91.Trace.offset (Winner.layer l) c + htWidth l c ≤ SFit.activeCount l := by
    rw [← offset_succ_eq]; exact offset_le_count l (by omega)
  set idx := Fold91.Trace.offset (Winner.layer l) c + j
  have hidxLt : idx < SFit.activeCount l := by omega
  set src := SFit.activeBase l + 24 * idx
  have hsrcAl : src % 8 = 0 := by unfold src; omega
  have hsrcHi : src + 24 ≤ MEMORY_BYTES := by unfold src MEMORY_BYTES; omega
  set m := 1 + htChainOff l + c
  have hmLo : 47 ≤ m := by omega
  have hmHi : m < 133 := by omega
  have hdstAl : slotA m % 8 = 0 := by unfold slotA; omega
  have hdstHi : slotA m + 24 ≤ MEMORY_BYTES := by unfold slotA MEMORY_BYTES; omega
  -- Part A: instructions 65..76 (12 steps)
  have hoblA : bActA.res.obligs s := by
    simp only [Result.obligs, bActA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA := blk bActA hc (by decide) hpc hoblA
  set u := bActA.res.toState s
  have hu_pc : u.pc = pcC 77 := by
    simp only [u, Result.toState, SymState.toState_pc, bActA.res, E.eval]; decide
  have hu_mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have hu_t0 : u.getReg .x5 = w (htWidth l c) := by
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h13, h15, h16]
    exact width_bv (by omega) (by omega) (by omega) (by omega)
  have hu_t1 : u.getReg .x6 = w j := by
    have hwEq := width_bv (W := htW l) (c := c) (cut := htCut l) (by omega) (by omega) (by omega) (by omega)
    have htopEq : w (htWidth l c) + 18446744073709551615#64 = w (htWidth l c - 1) :=
      add_neg1_bv hWpos (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h12, h13, h15, h16, hdigVal.2]
    rw [hwEq, ← hWval, htopEq]
    exact satSub_bv (by omega) (by omega)
  have hu_t2 : u.getReg .x7 = w src := by
    have hwEq := width_bv (W := htW l) (c := c) (cut := htCut l) (by omega) (by omega) (by omega) (by omega)
    have htopEq : w (htWidth l c) + 18446744073709551615#64 = w (htWidth l c - 1) :=
      add_neg1_bv hWpos (by omega)
    have hsat : (w (htWidth l c - 1) - w d) &&&
        (0#64 - if BitVec.ult (w d) (w (htWidth l c - 1)) then 1 else 0) = w j :=
      satSub_bv (by omega) (by omega)
    have h24 : (w j <<< 4) + (w j <<< 3) = w (24 * j) := mul24_bv (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h13, h15, h16, hdigVal.2,
      show (4#64 : Word).toNat % 64 = 4 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [hwEq, ← hWval, htopEq, hsat, h24, w, w, w, bv_ofNat_add]
    congr 1; unfold src idx; omega
  have hu_r1 : u.getReg .x1 = retPC := hr1
  have hu_10 : u.getReg .x10 = w (slotA m) := h10
  have hu_11 : u.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c) := h11
  have hu_12 : u.getReg .x12 = w (digBase + 8 * c) := h12
  have hu_13 : u.getReg .x13 = w c := h13
  have hu_14 : u.getReg .x14 = w (htL l) := h14
  have hu_15 : u.getReg .x15 = w (htW l) := h15
  have hu_16 : u.getReg .x16 = w (htCut l) := h16
  -- Part B: instructions 77..90 (14 steps)
  have hoblB : bActB.res.obligs u := by
    simp only [Result.obligs, bActB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, hu_t2, hu_10,
      show w src + 8#64 = w (src + 8) from bv_ofNat_add _ 8,
      show w src + 16#64 = w (src + 16) from bv_ofNat_add _ 16,
      show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega)⟩
  have hstB := blk bActB hc (by decide) hu_pc hoblB
  set t := bActB.res.toState u
  have hpt : NodeAt s (w src) ((a.getD c []).getD j 0) := by
    have hp := hrec.point c hclt j hjlt
    simp only [Fold91.Trace.Point, htop, Bool.false_eq_true, ↓reduceIte,
      Fold91.Trace.first, Nat.zero_add, Fold91.Trace.wide, Fold91.Trace.W] at hp
    exact hp
  have hnd : NodeAt t (w (slotA m)) ((a.getD c []).getD j 0) := by
    have ha8 : w src + 8#64 = w (src + 8) := bv_ofNat_add _ 8
    have ha16 : w src + 16#64 = w (src + 16) := bv_ofNat_add _ 16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m + 8) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)] at this; omega
    have hne02 : w (slotA m) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    have hne12 : w (slotA m + 8) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        BitVec.add_zero, hu_10, hu_t2, hb8, hb16, hne01, hne02, ↓reduceIte, hu_mem]
      exact hpt.1
    · rw [hb8]
      simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        hu_10, hu_t2, hb8, hb16, hne12, ↓reduceIte, hu_mem]
      exact hpt.2.1
    · rw [hb16]
      simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        hu_10, hu_t2, hb16, ↓reduceIte, hu_mem]
      exact hpt.2.2
  have hfr : MemEqOutside [(slotA m, slotA (m + 1))] s t := by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
      BitVec.add_zero, hu_10, hb8, hb16, h0, h8, h16, ↓reduceIte, hu_mem]
  have ht_pc : t.pc = if c + 1 < htL l then pcC 65 else pcC 91 := by
    have hc1 : w c + 1#64 = w (c + 1) := bv_ofNat_add c 1
    simp only [t, Result.toState, SymState.toState_pc, bActB.res, E.eval, BinOp.eval, CmpOp.eval,
      hu_13, hu_14, hc1, ult_ofNat (by omega : c + 1 < 2 ^ 64) (by omega : htL l < 2 ^ 64)]
    by_cases hlt : c + 1 < htL l
    · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]; decide
    · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, if_neg hlt]; decide
  have ht_10 : t.getReg .x10 = w (slotA (m + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_10, w, bv_ofNat_add]; congr 1
  have ht_11 : t.getReg .x11 =
      w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) (c + 1)) := by
    have h24 : (w (htWidth l c) <<< 4) + (w (htWidth l c) <<< 3) = w (24 * htWidth l c) :=
      mul24_bv (by omega)
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_11, hu_t0, show (4#64 : Word).toNat % 64 = 4 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, h24, w, bv_ofNat_add]
    congr 1; rw [offset_succ_eq]; omega
  have ht_12 : t.getReg .x12 = w (digBase + 8 * (c + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_12, w, bv_ofNat_add]; congr 1
  have ht_13 : t.getReg .x13 = w (c + 1) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_13, w, bv_ofNat_add]
  refine ⟨t, Steps.of_eq (hstA.trans hstB) (by decide) (by decide), ht_pc, hu_r1,
    ht_10, ht_11, ht_12, ht_13, hu_14, hu_15, hu_16, ?_, hnd⟩
  simpa only [m, Nat.add_assoc] using hfr

private theorem copyActive_loop {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    (l : Fin 3) {lf digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word}
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * htL l ≤ MEMORY_BYTES)
    (hdigDisj : digBase + 8 * htL l ≤ slotA 47 ∨ slotA 133 ≤ digBase)
    (hret : retPC &&& ~~~1#64 = retPC) :
    ∀ rem c (s : MachineState), 1 ≤ rem → c + rem = htL l →
      s.pc = pcC 65 → s.getReg .x1 = retPC →
      s.getReg .x10 = w (slotA (1 + htChainOff l + c)) →
      s.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c) →
      s.getReg .x12 = w (digBase + 8 * c) →
      s.getReg .x13 = w c → s.getReg .x14 = w (htL l) →
      s.getReg .x15 = w (htW l) → s.getReg .x16 = w (htCut l) →
      (∀ b < htL l, ds.getD b 0 < htW l ∧ s.getMem (w (digBase + 8 * b)) = w (ds.getD b 0)) →
      Fold91.Trace.Recorded (Winner.layer l) lf a s →
      ∃ t, Steps im s (26 * rem + 1) (26 * rem + 1) t ∧
        t.pc = retPC ∧
        t.getReg .x10 = w (slotA (1 + htChainOff l + htL l)) ∧
        t.getReg .x11 = w (SFit.activeBase (l.val + 1)) ∧
        MemEqOutside [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + htL l))] s t ∧
        ∀ b, c ≤ b → b < htL l → NodeAt t (w (slotA (1 + htChainOff l + b)))
          ((a.getD b []).getD (htWidth l b - 1 - ds.getD b 0) 0) := by
  obtain ⟨hOffLo, hOffHi, _, _, _, _, _, hsz⟩ := layer_params l
  obtain ⟨hroom, _, _⟩ := SFit.active_room l l.isLt
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro c s _ hcr hpc hr1 h10 h11 h12 h13 h14 h15 h16 hdig hrec
    obtain ⟨u, hst, hupc, hur1, hu10, hu11, hu12, hu13, hu14, hu15, hu16, hufr, hund⟩ :=
      copyActive_step hc l (by omega) hpc hr1 h10 h11 h12 h13 h14 h15 h16 hdigAl hdigHi
        (hdig c (by omega)) hrec
    cases rem with
    | zero =>
      have hce : c + 1 = htL l := by omega
      rw [if_neg (by omega)] at hupc
      have hretSt := Steps.of_ret hc 91 rfl u hupc
      set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
      have hcnt : Fold91.Trace.offset (Winner.layer l) (htL l) = SFit.activeCount l := by
        have := Fold91.Trace.count (Winner.layer l); rwa [hsz] at this
      refine ⟨t, Steps.of_eq (hst.trans hretSt) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · change u.getReg .x1 &&& ~~~1#64 = retPC; rw [hur1, hret]
      · simp only [t, MachineState.getReg_setPC, hu10, hce]
      · simp only [t, MachineState.getReg_setPC, hu11, hce, hcnt, hroom]
      · rw [← hce]; exact hufr
      · intro b hcb hblt
        have hbc : b = c := by omega
        subst hbc; exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < htL l, ds.getD b 0 < htW l ∧
          u.getMem (w (digBase + 8 * b)) = w (ds.getD b 0) := by
        intro b hb
        refine ⟨(hdig b hb).1, (hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr; rw [List.mem_singleton.mp hr]
        have hlt64 : digBase + 8 * b < 2 ^ 64 := by unfold MEMORY_BYTES at hdigHi; omega
        rw [w, bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢; omega
      have hrec' := recorded_keep_slot (by omega) hufr hrec
      obtain ⟨t, hst2, htpc, ht10, ht11, htfr, htnd⟩ :=
        ih (c + 1) u (by omega) (by omega) hupc hur1 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hdig' hrec'
      have hfrAll : MemEqOutside
          [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + htL l))] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA; omega) hufr).trans
          (memEqOutside_grow (by unfold slotA; omega) le_rfl htfr)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, ht10, ht11, hfrAll, ?_⟩
      intro b hcb hblt
      by_cases hbc : b = c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt

/-! ### T3 bitmap reconstruction loop (indices 38..62) -/

private theorem cacheAt_keep_slot {cache : Sparse.Cache} {s t : MachineState} {lo hi : Nat}
    (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    Fold91.Trace.TopLoop.CacheAt t cache := by
  apply hca.keep
  intro a haLo _
  apply hfr
  intro r hr; rw [List.mem_singleton.mp hr]
  unfold slotA; omega

private theorem t3_step {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    {lf3 c digBase : Nat} {cache : Sparse.Cache} {ds : List Nat} {s : MachineState}
    (hlf : lf3 < 412) (hclt : c < 22)
    (hpc : s.pc = pcC 38)
    (h10 : s.getReg .x10 = w (slotA (111 + c)))
    (h11 : s.getReg .x11 = w (lf3 * 946 + c * 43))
    (h12 : s.getReg .x12 = w (digBase + 8 * c))
    (h13 : s.getReg .x13 = w c)
    (h14 : s.getReg .x14 = w 22)
    (h15 : s.getReg .x15 = w 0x100000)
    (h16 : s.getReg .x16 = w SFit.bitmap)
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * 22 ≤ MEMORY_BYTES)
    (hdigVal : ds.getD c 0 < 43 ∧ s.getMem (w (digBase + 8 * c)) = w (ds.getD c 0))
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    ∃ t, Steps im s 25 25 t ∧
      t.pc = (if c + 1 < 22 then pcC 38 else pcC 63) ∧
      t.getReg .x10 = w (slotA (111 + (c + 1))) ∧
      t.getReg .x11 = w (lf3 * 946 + (c + 1) * 43) ∧
      t.getReg .x12 = w (digBase + 8 * (c + 1)) ∧
      t.getReg .x13 = w (c + 1) ∧
      t.getReg .x14 = w 22 ∧
      t.getReg .x15 = w 0x100000 ∧
      t.getReg .x16 = w SFit.bitmap ∧
      MemEqOutside [(slotA (111 + c), slotA (111 + (c + 1)))] s t ∧
      NodeAt t (w (slotA (111 + c)))
        (Sparse.read (cache.getD lf3 []) c (42 - ds.getD c 0)) := by
  set d := ds.getD c 0
  set j := 42 - d
  have hjlt : j < 43 := by omega
  set idx := Fold91.Trace.TopLoop.index lf3 c j
  have hidxEq : lf3 * 946 + c * 43 + j = idx := by
    unfold idx Fold91.Trace.TopLoop.index; omega
  have hidxLt : idx < SFit.points := by
    have : SFit.points = 389752 := rfl
    omega
  obtain ⟨hdHi, hbHi, hce, hceLe⟩ := SFit.cache_room idx hidxLt
  set dAddr := Fold91.Trace.dataAddr idx
  set bAddr := Fold91.Trace.bitAddr idx
  have hdAl : dAddr % 8 = 0 := by unfold dAddr Fold91.Trace.dataAddr; omega
  have hdLt : dAddr + 16 ≤ MEMORY_BYTES := by
    unfold dAddr Fold91.Trace.dataAddr MEMORY_BYTES
    have : SFit.bitmap = 0x6f2780 := rfl; omega
  have hbAl : bAddr % 8 = 0 := by
    unfold bAddr Fold91.Trace.bitAddr
    have : SFit.bitmap = 0x6f2780 := rfl; omega
  have hbLt : bAddr + 8 ≤ MEMORY_BYTES := by
    unfold bAddr Fold91.Trace.bitAddr MEMORY_BYTES; omega
  set m := 111 + c
  have hdstAl : slotA m % 8 = 0 := by unfold slotA; omega
  have hdstHi : slotA m + 24 ≤ MEMORY_BYTES := by unfold slotA MEMORY_BYTES; omega
  -- Part A: instructions 38..49 (12 steps)
  have hoblA : bT3A.res.obligs s := by
    simp only [Result.obligs, bT3A.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA := blk bT3A hc (by decide) hpc hoblA
  set u := bT3A.res.toState s
  have hu_pc : u.pc = pcC 50 := by
    simp only [u, Result.toState, SymState.toState_pc, bT3A.res, E.eval]; decide
  have hu_mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have hsat : (42#64 - w d) &&& (0#64 - if BitVec.ult (w d) 42#64 then 1 else 0) = w j :=
    satSub_bv (T := 42) (by decide) (by omega)
  have haddIdx : w (lf3 * 946 + c * 43) + w j = w idx := by
    rw [w, w, w, bv_ofNat_add, hidxEq]
  have hu_t1 : u.getReg .x6 = w idx := by
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, hdigVal.2]
    rw [hsat, haddIdx]
  have hu_t2 : u.getReg .x7 = w dAddr := by
    have h16m : w idx <<< 4 = w (16 * idx) := by
      rw [shl_ofNat (by omega)]; congr 1; omega
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h15, hdigVal.2,
      show (4#64 : Word).toNat % 64 = 4 from rfl]
    rw [hsat, haddIdx, h16m, w, w, w, bv_ofNat_add]; rfl
  have hu_t0 : u.getReg .x5 = w bAddr := by
    have hdm : (w idx >>> 6) <<< 3 = w (8 * (idx / 64)) := div64_mul8_bv (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h16, hdigVal.2,
      show (6#64 : Word).toNat % 64 = 6 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [hsat, haddIdx, hdm, w, w, w, bv_ofNat_add]; rfl
  have hu_10 : u.getReg .x10 = w (slotA m) := h10
  have hu_11 : u.getReg .x11 = w (lf3 * 946 + c * 43) := h11
  have hu_12 : u.getReg .x12 = w (digBase + 8 * c) := h12
  have hu_13 : u.getReg .x13 = w c := h13
  have hu_14 : u.getReg .x14 = w 22 := h14
  have hu_15 : u.getReg .x15 = w 0x100000 := h15
  have hu_16 : u.getReg .x16 = w SFit.bitmap := h16
  -- Part B: instructions 50..62 (13 steps)
  have hoblB : bT3B.res.obligs u := by
    simp only [Result.obligs, bT3B.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, hu_t0, hu_t2, hu_10,
      show w dAddr + 8#64 = w (dAddr + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega)⟩
  have hstB := blk bT3B hc (by decide) hu_pc hoblB
  set t := bT3B.res.toState u
  have hcached := hca.2 lf3 hlf c hclt j hjlt
  set nd := Sparse.read (cache.getD lf3 []) c j
  have hnd : NodeAt t (w (slotA m)) nd := by
    have hd8 : w dAddr + 8#64 = w (dAddr + 8) := bv_ofNat_add _ 8
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m + 8) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)] at this; omega
    have hne02 : w (slotA m) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    have hne12 : w (slotA m + 8) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BitVec.add_zero, hu_10, hu_t2, hb8, hb16, hne01, hne02, ↓reduceIte, hu_mem]
      exact hcached.1.1
    · rw [hb8]
      simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu_10, hu_t2, hb8, hb16, hne12, ↓reduceIte, hu_mem]
      rw [hd8]; exact hcached.1.2
    · rw [hb16]
      simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu_10, hu_t0, hu_t1, hb16, ↓reduceIte, hu_mem]
      exact hiBit_extract (by omega) hcached.2
  have hfr : MemEqOutside [(slotA m, slotA (m + 1))] s t := by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
      BitVec.add_zero, hu_10, hb8, hb16, h0, h8, h16, ↓reduceIte, hu_mem]
  have ht_pc : t.pc = if c + 1 < 22 then pcC 38 else pcC 63 := by
    have hc1 : w c + 1#64 = w (c + 1) := bv_ofNat_add c 1
    simp only [t, Result.toState, SymState.toState_pc, bT3B.res, E.eval, BinOp.eval, CmpOp.eval,
      hu_13, hu_14, hc1, ult_ofNat (by omega : c + 1 < 2 ^ 64) (by decide : 22 < 2 ^ 64)]
    by_cases hlt : c + 1 < 22
    · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]; decide
    · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, if_neg hlt]; decide
  have ht_10 : t.getReg .x10 = w (slotA (m + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_10, w, bv_ofNat_add]; congr 1
  have ht_11 : t.getReg .x11 = w (lf3 * 946 + (c + 1) * 43) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_11, w, bv_ofNat_add]; congr 1; omega
  have ht_12 : t.getReg .x12 = w (digBase + 8 * (c + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_12, w, bv_ofNat_add]; congr 1
  have ht_13 : t.getReg .x13 = w (c + 1) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_13, w, bv_ofNat_add]
  refine ⟨t, Steps.of_eq (hstA.trans hstB) (by decide) (by decide), ht_pc,
    ht_10, ht_11, ht_12, ht_13, hu_14, hu_15, hu_16, ?_, hnd⟩
  simpa only [m, Nat.add_assoc] using hfr

private theorem t3_loop {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    {lf3 digBase : Nat} {cache : Sparse.Cache} {ds : List Nat}
    (hlf : lf3 < 412)
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * 22 ≤ MEMORY_BYTES)
    (hdigDisj : slotA 133 ≤ digBase) :
    ∀ rem c (s : MachineState), 1 ≤ rem → c + rem = 22 →
      s.pc = pcC 38 →
      s.getReg .x10 = w (slotA (111 + c)) →
      s.getReg .x11 = w (lf3 * 946 + c * 43) →
      s.getReg .x12 = w (digBase + 8 * c) →
      s.getReg .x13 = w c → s.getReg .x14 = w 22 →
      s.getReg .x15 = w 0x100000 → s.getReg .x16 = w SFit.bitmap →
      (∀ b < 22, ds.getD b 0 < 43 ∧ s.getMem (w (digBase + 8 * b)) = w (ds.getD b 0)) →
      Fold91.Trace.TopLoop.CacheAt s cache →
      ∃ t, Steps im s (25 * rem) (25 * rem) t ∧
        t.pc = pcC 63 ∧
        MemEqOutside [(slotA (111 + c), slotA 133)] s t ∧
        ∀ b, c ≤ b → b < 22 → NodeAt t (w (slotA (111 + b)))
          (Sparse.read (cache.getD lf3 []) b (42 - ds.getD b 0)) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro c s _ hcr hpc h10 h11 h12 h13 h14 h15 h16 hdig hca
    obtain ⟨u, hst, hupc, hu10, hu11, hu12, hu13, hu14, hu15, hu16, hufr, hund⟩ :=
      t3_step hc hlf (by omega) hpc h10 h11 h12 h13 h14 h15 h16 hdigAl hdigHi
        (hdig c (by omega)) hca
    cases rem with
    | zero =>
      have hce : 111 + (c + 1) = 133 := by omega
      rw [if_neg (by omega)] at hupc
      refine ⟨u, Steps.of_eq hst (by omega) (by omega), hupc, ?_, ?_⟩
      · rwa [hce] at hufr
      · intro b hcb hblt
        have hbc : b = c := by omega
        subst hbc; exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < 22, ds.getD b 0 < 43 ∧
          u.getMem (w (digBase + 8 * b)) = w (ds.getD b 0) := by
        intro b hb
        refine ⟨(hdig b hb).1, (hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr; rw [List.mem_singleton.mp hr]
        have hlt64 : digBase + 8 * b < 2 ^ 64 := by unfold MEMORY_BYTES at hdigHi; omega
        rw [w, bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢; omega
      have hca' := cacheAt_keep_slot (by omega) hufr hca
      obtain ⟨t, hst2, htpc, htfr, htnd⟩ :=
        ih (c + 1) u (by omega) (by omega) hupc hu10 hu11 hu12 hu13 hu14 hu15 hu16 hdig' hca'
      have hfrAll : MemEqOutside [(slotA (111 + c), slotA 133)] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA; omega) hufr).trans
          (memEqOutside_grow (by unfold slotA; omega) le_rfl htfr)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, hfrAll, ?_⟩
      intro b hcb hblt
      by_cases hbc : b = c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt

/-! ### Record pointer and WotsOK helpers -/

private theorem recordAt_bounds {l : Fin 3} {k : Nat} (hk : k < 26) :
    (Retry.recordAt l k + 8) % 8 = 0 ∧
    Retry.recordAt l k + 8 + 8 * htL (l.val + 1) ≤ MEMORY_BYTES ∧
    slotA 133 ≤ Retry.recordAt l k + 8 := by
  have hroom := Retry.record_room (i := k) (by unfold REJ_CAP; omega)
  have h1 := hroom.1
  have h2 := hroom.2.1
  have h3 := hroom.2.2.1
  have h4 := hroom.2.2.2.1
  have h5 := hroom.2.2.2.2.1 l l.isLt
  have h6 := hroom.2.2.2.2.2.1
  have h7 := hroom.2.2.2.2.2.2
  have hrecLo : 0xb80000 ≤ Retry.recordAt l k := by
    unfold Retry.recordAt Retry.base SFit.retry; omega
  have hrecHi : Retry.recordAt l k + 8 * (1 + htL (l.val + 1)) ≤ 0xeda000 := by
    have hstep : Retry.recordAt (l.val + 1) k ≤ Retry.recordAt 3 k := by
      unfold Retry.recordAt; fin_cases l <;> omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Retry.recordAt Retry.base SFit.retry; omega
  · unfold MEMORY_BYTES; omega
  · unfold slotA; omega

private theorem winAt_digits {s : MachineState} {l : Fin 3} {k tree : Nat} {win : Selected}
    (hw : Retry.WinAt s l k tree win) :
    ∀ b < htL (l.val + 1), win.word.getD b 0 < htW (l.val + 1) ∧
      s.getMem (w (Retry.recordAt l k + 8 + 8 * b)) = w (win.word.getD b 0) := by
  intro b hb
  obtain ⟨h1, h2⟩ := hw.digit b hb
  refine ⟨h1, ?_⟩
  rw [show Retry.recordAt l k + 8 + 8 * b = Retry.recordAt l k + 8 * (1 + b) by omega]
  exact h2

private theorem wotsOK0_lt {ds : List Nat} (hok : WotsOK 0 ds) :
    ∀ b < htL 0, ds.getD b 0 < htW 0 := by
  intro b hb
  have hv : ds.getD b 0 < (Fold.row 0).width b := hok.2.1 b hb
  have hw : (Fold.row 0).width b ≤ htW 0 := by
    unfold S54F.Row.width
    have hlay : htW ((Fold.row 0).layer : Nat) = htW 0 := rfl
    rw [hlay]; omega
  omega

private theorem mem_frame_out {s t : MachineState} {lo hi : Nat} {a : Nat}
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t) (hlo : 47 ≤ lo) (hhi : hi ≤ 133)
    (ha64 : a < 2 ^ 64) (hout : a < slotA 47 ∨ slotA 133 ≤ a) :
    t.getMem (w a) = s.getMem (w a) := by
  apply hfr
  intro r hr; rw [List.mem_singleton.mp hr]
  rw [w, bv_ofNat_toNat_of_lt ha64]
  unfold slotA at hout ⊢; omega

private theorem chains_getD_open (p : HTPos) (l : Nat) (win : Selected) (a : Active)
    (ds : List Nat) {b : Nat} (hb : b < htL l) :
    (openLayer p l win a ds).chains.getD b 0 =
      (a.getD b []).getD (htWidth l b - 1 - ds.getD b 0) 0 := by
  simp [openLayer, List.getD_eq_getElem?_getD, hb]

private theorem chains_getD_top (p : HTPos) (top : Scheme.Top) (ds : List Nat)
    {b : Nat} (hb : b < htL 3) :
    (topLayer p top ds).chains.getD b 0 =
      Sparse.read (top.cache.getD (p.leafAt 3) []) b (42 - ds.getD b 0) := by
  have hw : htWidth 3 b - 1 = 42 := by unfold htWidth htW htCut; simp
  simp [topLayer, List.getD_eq_getElem?_getD, hb, hw]

end RvsChains

/-- Yukon R-e: the chains block is the word list placed in the lower search's old walk words. -/
theorem chains_words : chainsCode = Sr.UO.Retry.chainsWords := by decide

theorem chains_run {im : Image} (hc : CodeAt im 0x20f8 chainsCode) : ChainsSpec im := by
  open RvsChains in
  intro p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds hret hpc hwdig hwok
  obtain ⟨k0, hk0, hptr0, hwin0⟩ := hret.zero.record
  obtain ⟨k1, hk1, hptr1, hwin1⟩ := hret.one.record
  obtain ⟨k2, hk2, hptr2, hwin2⟩ := hret.two.record
  -- Layer 0 setup (indices 0..9)
  have hst0a := blk bL0 hc (by decide) hpc trivial
  set s0 := bL0.res.toState s
  have hs0_mem : ∀ q, s0.getMem q = s.getMem q := fun _ => rfl
  have hdig0 : ∀ b < htL 0, ds.getD b 0 < htW 0 ∧
      s0.getMem (w (0x1260 + 8 * b)) = w (ds.getD b 0) := by
    intro b hb
    refine ⟨wotsOK0_lt hwok b hb, ?_⟩
    rw [hs0_mem, show w (0x1260 + 8 * b) = ADDR_WOTS_DIGS + w (8 * b) from (bv_ofNat_add _ _).symm]
    exact hwdig b hb
  obtain ⟨s1, hst0b, hs1_pc, hs1_10, hs1_11, hs1_fr, hs1_nd0⟩ :=
    copyActive_loop hc 0 (digBase := 0x1260) (ds := ds) (retPC := pcC 10)
      (by decide) (by decide) (by unfold slotA; decide) (by decide)
      21 0 s0 (by decide) (by decide)
      (by simp only [s0, Result.toState, SymState.toState_pc, bL0.res, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval])
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval])
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      hdig0 (recorded_keep_slot (s := s) (t := s0) (lo := 47) (hi := 47) (by decide)
        (fun _ _ => rfl) hret.zero.trace)
  have hfr01 : MemEqOutside [(slotA 47, slotA 68)] s s1 := hs1_fr
  -- Layer 1 setup (indices 10..17)
  have hst1a := blk bL1 hc (by decide) hs1_pc trivial
  set s1' := bL1.res.toState s1
  have hs1'_mem : ∀ q, s1'.getMem q = s1.getMem q := fun _ => rfl
  have hptr0_s1 : s1.getMem 0x1a048#64 = w (Retry.recordAt 0 k0) :=
    (mem_frame_out hfr01 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr0
  obtain ⟨hr0Al, hr0Hi, hr0Disj⟩ := recordAt_bounds (l := 0) hk0
  have hdig1 : ∀ b < htL 1, w0.word.getD b 0 < htW 1 ∧
      s1'.getMem (w (Retry.recordAt 0 k0 + 8 + 8 * b)) = w (w0.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 0) hwin0 b hb
    refine ⟨h1, ?_⟩
    rw [hs1'_mem]
    change b < 22 at hb
    change Retry.recordAt 0 k0 + 8 + 8 * 22 ≤ MEMORY_BYTES at hr0Hi
    change slotA 133 ≤ Retry.recordAt 0 k0 + 8 at hr0Disj
    exact (mem_frame_out hfr01 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr0Hi; omega) (Or.inr (by omega))).trans h2
  have hrec1 : Fold91.Trace.Recorded (Winner.layer 1) (gd.pos.leafAt 1) a1 s1' :=
    recorded_keep_slot (by decide) hfr01 hret.one.trace
  obtain ⟨s2, hst1b, hs2_pc, hs2_10, hs2_11, hs2_fr, hs2_nd1⟩ :=
    copyActive_loop hc 1 (digBase := Retry.recordAt 0 k0 + 8) (ds := w0.word) (retPC := pcC 18)
      hr0Al hr0Hi (Or.inr hr0Disj) (by decide)
      22 0 s1' (by decide) (by decide)
      (by simp only [s1', Result.toState, SymState.toState_pc, bL1.res, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      hs1_10 hs1_11
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval,
            BinOp.eval, hptr0_s1, w, bv_ofNat_add])
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval])
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      hdig1 hrec1
  have hfr02 : MemEqOutside [(slotA 47, slotA 90)] s s2 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr01).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs2_fr)
  -- Layer 2 setup (indices 18..25)
  have hst2a := blk bL2 hc (by decide) hs2_pc trivial
  set s2' := bL2.res.toState s2
  have hs2'_mem : ∀ q, s2'.getMem q = s2.getMem q := fun _ => rfl
  have hptr1_s2 : s2.getMem 0x1a050#64 = w (Retry.recordAt 1 k1) :=
    (mem_frame_out hfr02 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr1
  obtain ⟨hr1Al, hr1Hi, hr1Disj⟩ := recordAt_bounds (l := 1) hk1
  have hdig2 : ∀ b < htL 2, w1.word.getD b 0 < htW 2 ∧
      s2'.getMem (w (Retry.recordAt 1 k1 + 8 + 8 * b)) = w (w1.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 1) hwin1 b hb
    refine ⟨h1, ?_⟩
    rw [hs2'_mem]
    change b < 21 at hb
    change Retry.recordAt 1 k1 + 8 + 8 * 21 ≤ MEMORY_BYTES at hr1Hi
    change slotA 133 ≤ Retry.recordAt 1 k1 + 8 at hr1Disj
    exact (mem_frame_out hfr02 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr1Hi; omega) (Or.inr (by omega))).trans h2
  have hrec2 : Fold91.Trace.Recorded (Winner.layer 2) (gd.pos.leafAt 2) a2 s2' :=
    recorded_keep_slot (by decide) hfr02 hret.two.trace
  obtain ⟨s3, hst2b, hs3_pc, hs3_10, _, hs3_fr, hs3_nd2⟩ :=
    copyActive_loop hc 2 (digBase := Retry.recordAt 1 k1 + 8) (ds := w1.word) (retPC := pcC 26)
      hr1Al hr1Hi (Or.inr hr1Disj) (by decide)
      21 0 s2' (by decide) (by decide)
      (by simp only [s2', Result.toState, SymState.toState_pc, bL2.res, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      hs2_10 hs2_11
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval,
            BinOp.eval, hptr1_s2, w, bv_ofNat_add])
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval])
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      hdig2 hrec2
  have hfr03 : MemEqOutside [(slotA 47, slotA 111)] s s3 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr02).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs3_fr)
  -- Layer 3 (T3) setup (indices 26..37)
  have hst3a := blk bL3Init hc (by decide) hs3_pc trivial
  set s3' := bL3Init.res.toState s3
  have hs3'_mem : ∀ q, s3'.getMem q = s3.getMem q := fun _ => rfl
  have hlf3 : gd.pos.leafAt 3 < 412 := gd.pos.lf3.isLt
  have hlf3_s3 : s3.getMem 0x1100#64 = w (gd.pos.leafAt 3) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans
      (hret.digest.leaf 3 (by decide))
  have hptr2_s3 : s3.getMem 0x1a058#64 = w (Retry.recordAt 2 k2) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr2
  obtain ⟨hr2Al, hr2Hi, hr2Disj⟩ := recordAt_bounds (l := 2) hk2
  have hdig3 : ∀ b < 22, w2.word.getD b 0 < 43 ∧
      s3'.getMem (w (Retry.recordAt 2 k2 + 8 + 8 * b)) = w (w2.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 2) hwin2 b hb
    refine ⟨h1, ?_⟩
    rw [hs3'_mem]
    change Retry.recordAt 2 k2 + 8 + 8 * 22 ≤ MEMORY_BYTES at hr2Hi
    change slotA 133 ≤ Retry.recordAt 2 k2 + 8 at hr2Disj
    exact (mem_frame_out hfr03 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr2Hi; omega) (Or.inr (by omega))).trans h2
  have hca3 : Fold91.Trace.TopLoop.CacheAt s3' top.cache :=
    cacheAt_keep_slot (by decide) hfr03 hret.saved.saves
  have hmul946 : w (gd.pos.leafAt 3) * 946#64 = w (gd.pos.leafAt 3 * 946 + 0 * 43) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, w, bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by decide : 946 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 * 946 + 0 * 43 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mul, Nat.add_zero]
  obtain ⟨s4, hst3b, hs4_pc, hs4_fr, hs4_nd3⟩ :=
    t3_loop hc hlf3 hr2Al hr2Hi hr2Disj 22 0 s3' (by decide) (by decide)
      (by simp only [s3', Result.toState, SymState.toState_pc, bL3Init.res, E.eval]; decide)
      hs3_10
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval,
            BinOp.eval, hlf3_s3]; exact hmul946)
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval,
            BinOp.eval, hptr2_s3, w, bv_ofNat_add]; rfl)
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval]; decide)
      hdig3 hca3
  -- Exit jump to 0x3dc4 (indices 63..64)
  have hstEx := blk bExit hc (by decide) hs4_pc trivial
  set t := bExit.res.toState s4
  have ht_pc : t.pc = 0x3dc4#64 := by
    simp only [t, Result.toState, SymState.toState_pc, bExit.res, E.eval]
  -- Combine frames and step/cycle counts
  have hfr14 : MemEqOutside [(slotA 68, slotA 133)] s1 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hs2_fr).trans
      ((memEqOutside_grow (by unfold slotA; decide) (by unfold slotA; decide) hs3_fr).trans
        (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr))
  have hfr24 : MemEqOutside [(slotA 90, slotA 133)] s2 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hs3_fr).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr)
  have hfrAll : MemEqOutside [(slotA 47, slotA 133)] s t :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr03).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr)
  have hfrOut : MemEqOutside chainWrites s t :=
    hfrAll.mono fun q hq r hr => by
      rw [List.mem_singleton.mp hr]
      exact hq _ (List.mem_cons_self ..)
  have hstepsAll : Steps im s 2257 2260 t :=
    Steps.of_eq
      (((((((hst0a.trans hst0b).trans hst1a).trans hst1b).trans hst2a).trans hst2b).trans
        hst3a).trans hst3b |>.trans hstEx)
      (by simp [bL0.res, bL1.res, bL2.res, bL3Init.res, bExit.res])
      (by simp [bL0.res, bL1.res, bL2.res, bL3Init.res, bExit.res])
  refine ⟨t, 2257, 2260, by decide, by decide, hstepsAll, ht_pc, hfrOut, ?_⟩
  intro l hl b hb
  interval_cases l
  · change b < 21 at hb
    change NodeAt t (w (slotA (47 + b))) ((openLayer gd.pos 0 w0 a0 ds).chains.getD b 0)
    rw [chains_getD_open gd.pos 0 w0 a0 ds hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr14
      (hs1_nd0 b (Nat.zero_le _) hb)
  · change b < 22 at hb
    change NodeAt t (w (slotA (68 + b))) ((openLayer gd.pos 1 w1 a1 w0.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 1 w1 a1 w0.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr24
      (hs2_nd1 b (Nat.zero_le _) hb)
  · change b < 21 at hb
    change NodeAt t (w (slotA (90 + b))) ((openLayer gd.pos 2 w2 a2 w1.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 2 w2 a2 w1.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hs4_fr
      (hs3_nd2 b (Nat.zero_le _) hb)
  · change NodeAt t (w (slotA (111 + b))) ((topLayer gd.pos top w2.word).chains.getD b 0)
    rw [chains_getD_top gd.pos top w2.word hb]
    exact hs4_nd3 b (Nat.zero_le _) hb

/-- Yukon R-e: the chains at 0x20f8, from the lower search's link (`Retry.Linked.chains`). -/
theorem chains_run_at {im : Image} (hc : CodeAt im 0x20f8 Sr.UO.Retry.chainsWords) : ChainsSpec im :=
  chains_run (by rw [chains_words]; exact hc)

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
