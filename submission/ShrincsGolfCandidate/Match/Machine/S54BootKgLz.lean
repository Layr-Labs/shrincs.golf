import ShrincsGolfCandidate.Match.Machine.S54BootLz

/-! # Keygen boot: byte-lane LZ for the `864 B` top book

The keygen data is a `464 B` stream (`125` halfword tokens, `208` literal bytes, 6 zero bytes)
followed by `FoldGen.kgDesc` (32 B, at `0xffffe0`).  `kgGen2Code` (65 words at `0x3660`) decodes the
book straight to `0xfff690` with the sign boot's `lzCode` (`BootLz.lz_outer`, one block of
`216` words), sets `x10 = 0xfff9f0`, `x2 = 0xffffe0`, then runs the A2 fold-table generator
(`FoldGen.tabCode`) and jumps to `0x3338`. -/

namespace ShrincsGolfCandidate.S2769.Machine.BootKgLz

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.BootNtt (W)
open ShrincsGolfCandidate.S2769.Machine.BootLz
open ShrincsGolfCandidate.S2769.Machine.BootRle
open ShrincsGolfCandidate.S2769.Machine.FoldGen
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- `x5 = x2` (tokens), `x28 = x6 = x2 + 250` (token end, literals), `x7 = 0xfff690`, `x9 = x7 + 864` (lane end), `x11 = 863`. -/
def kgLzInitCode : List (BitVec 32) := [
  0x00010293#32, 0x0fa10e13#32, 0x0fa10313#32, 0x00fff3b7#32, 0x69038393#32, 0x36038493#32, 0x35f00593#32
]

/-- `x10 = 0xfff9f0` (fold table), `x2 = 0xffffe0` (descriptor). -/
def kgLzExitCode : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x1d010113#32
]

def kgToks : List (Nat × Nat) := [
  (14, 0), (8, 1), (3, 0), (9, 12), (9, 0), (7, 16), (1, 0), (5, 42), (3, 0), (5, 14), (11, 0), (7, 32),
  (1, 0), (5, 22), (4, 0), (10, 1), (3, 0), (9, 32), (9, 0), (8, 16), (9, 0), (6, 16), (4, 8), (6, 0),
  (7, 112), (3, 16), (6, 0), (10, 16), (22, 0), (3, 13), (7, 16), (2, 0), (4, 0), (7, 1), (3, 0), (10, 1),
  (5, 0), (5, 10), (10, 0), (6, 16), (10, 0), (6, 16), (2, 0), (6, 50), (2, 0), (6, 16), (1, 0), (7, 16),
  (2, 0), (6, 16), (1, 0), (7, 87), (2, 0), (6, 16), (1, 0), (7, 32), (2, 0), (7, 16), (7, 114), (2, 0),
  (6, 16), (1, 0), (7, 16), (2, 0), (6, 16), (8, 150), (2, 0), (14, 16), (5, 0), (11, 178), (5, 0), (7, 12),
  (2, 189), (4, 0), (5, 1), (3, 0), (6, 9), (2, 0), (6, 7), (2, 0), (6, 8), (1, 0), (7, 23), (2, 0),
  (6, 8), (1, 0), (7, 16), (3, 0), (13, 1), (1, 0), (15, 16), (1, 0), (15, 16), (2, 0), (14, 16), (3, 0),
  (13, 16), (1, 0), (15, 32), (3, 0), (14, 16), (15, 32), (5, 0), (12, 16), (2, 32), (11, 16), (1, 0), (27, 1),
  (1, 0), (15, 16), (1, 0), (15, 16), (1, 0), (15, 16), (1, 0), (15, 16), (1, 0), (15, 16), (1, 0), (31, 16),
  (1, 0), (17, 16), (30, 1), (1, 0), (27, 28)
]

def kgLits : List (BitVec 8) := [
  0, 0, 136, 0, 1, 0, 13, 0, 1, 0, 0, 0, 4, 0, 1, 0, 92, 64, 0, 0, 0, 2, 0, 221,
  128, 128, 112, 34, 36, 64, 16, 0, 96, 128, 0, 0, 8, 0, 218, 32, 64, 224, 160, 16, 64, 0, 32, 0,
  121, 176, 0, 0, 0, 39, 0, 121, 1, 16, 32, 0, 0, 25, 0, 140, 1, 64, 32, 78, 0, 13, 1, 192,
  224, 50, 0, 13, 1, 160, 32, 156, 0, 5, 0, 224, 160, 0, 0, 192, 0, 0, 0, 120, 0, 72, 0, 100,
  0, 5, 0, 192, 160, 56, 0, 236, 0, 210, 0, 236, 2, 0, 28, 1, 0, 236, 50, 81, 32, 0, 0, 0,
  0, 5, 0, 162, 44, 25, 16, 0, 0, 0, 0, 2, 0, 8, 108, 102, 4, 59, 144, 40, 201, 208, 30, 137,
  16, 22, 254, 172, 53, 175, 26, 52, 184, 174, 191, 42, 210, 49, 0, 151, 89, 210, 49, 0, 64, 152, 0, 218,
  0, 8, 112, 152, 0, 64, 112, 216, 5, 122, 217, 1, 127, 217, 0, 130, 132, 136, 218, 139, 218, 39, 142, 150,
  218, 78, 152, 218, 56, 0, 13, 0, 112, 96, 80, 64, 48, 32, 16, 1
]

def kgBookW : List (BitVec 32) := [
  0x0098ec00#32, 0x00000000#32, 0x00dad288#32, 0x00000000#32, 0x00000001#32, 0x00000000#32, 0x0000000d#32, 0x00000000#32,
  0x00000001#32, 0x00080000#32, 0x00700000#32, 0x0098ec00#32, 0x00000204#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00400000#32, 0x00000000#32, 0x00000000#32, 0x00000001#32, 0x00000000#32,
  0x00001c5c#32, 0x00000100#32, 0x00700000#32, 0x00d8ec00#32, 0x70003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00055140#32, 0x00002000#32, 0x00000000#32, 0x00000000#32, 0x00000002#32, 0x00000000#32,
  0x000005dd#32, 0x00000080#32, 0x007aa280#32, 0x00d92c00#32, 0x60003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00011970#32, 0x00001000#32, 0x00000000#32, 0x00000000#32, 0x00000004#32, 0x00000000#32,
  0x00000222#32, 0x00000024#32, 0x007f0840#32, 0x00d96c00#32, 0x50003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000010#32, 0x00000000#32, 0x00006660#32, 0x00000480#32, 0x00000000#32, 0x00000000#32, 0x00000008#32, 0x00000000#32,
  0x000000da#32, 0x00000020#32, 0x00823b40#32, 0x00d99000#32, 0x40003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x000028e0#32, 0x00000400#32, 0x00000000#32, 0x00000000#32, 0x00000010#32, 0x00000000#32,
  0x000000a0#32, 0x00000010#32, 0x0084c940#32, 0x00d9d000#32, 0x30003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00001e00#32, 0x00000200#32, 0x00000000#32, 0x00000000#32, 0x00000020#32, 0x00000000#32,
  0x00000079#32, 0x00000020#32, 0x00888940#32, 0x00da1000#32, 0x20003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x000016b0#32, 0x00000400#32, 0x00000000#32, 0x00000000#32, 0x00000027#32, 0x00000000#32,
  0x00000079#32, 0x00000001#32, 0x008bfe10#32, 0x00daac00#32, 0x20273200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x000016b0#32, 0x00000020#32, 0x00000000#32, 0x00000000#32, 0x00000019#32, 0x00000000#32,
  0x0000008c#32, 0x00000001#32, 0x008e3540#32, 0x00daaf20#32, 0x10003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00001a40#32, 0x00000020#32, 0x00000000#32, 0x00000000#32, 0x0000004e#32, 0x00000000#32,
  0x0000000d#32, 0x00000001#32, 0x009634c0#32, 0x00dab8e0#32, 0x104e3200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000270#32, 0x00000020#32, 0x00000000#32, 0x00000000#32, 0x00000032#32, 0x00000000#32,
  0x0000000d#32, 0x00000001#32, 0x0096aea0#32, 0x00dabf20#32, 0x00003200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000270#32, 0x00000020#32, 0x00000000#32, 0x00000000#32, 0x0000009c#32, 0x00000000#32,
  0x00000005#32, 0x00000000#32, 0x00982ae0#32, 0x00dad2a0#32, 0x01383100#32, 0x00000000#32, 0x000d97c0#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000078#32, 0x00000000#32, 0x00000048#32, 0x00000000#32, 0x00000064#32, 0x00000000#32,
  0x00000005#32, 0x00000000#32, 0x009859c0#32, 0x00dad2a0#32, 0x00003100#32, 0x00000000#32, 0x000d4000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000078#32, 0x00000000#32, 0x00000048#32, 0x00000000#32, 0x00000138#32, 0x00000000#32
]

def kgStream : List (BitVec 8) := tokHalves kgToks ++ kgLits ++ List.replicate 6 0
def kgData : List (BitVec 8) := kgStream ++ kgDesc

theorem kgToks_length : kgToks.length = 125 := by decide +kernel
theorem kgLits_length : kgLits.length = 208 := by decide +kernel
theorem kgBookW_length : kgBookW.length = 216 := by decide +kernel
theorem kgStream_length : kgStream.length = 464 := by
  simp only [kgStream, List.length_append, tokHalves_length, kgToks_length, kgLits_length, List.length_replicate]
theorem kgData_length : kgData.length = 496 := by
  rw [kgData, List.length_append, kgStream_length, kgDesc_length]

theorem kg_book_beq : (Sr.Packed.Setup.book 3 == kgBookW.flatMap u32le) = true := by decide +kernel
theorem kg_book_eq : Sr.Packed.Setup.book 3 = kgBookW.flatMap u32le := beq_iff_eq.mp kg_book_beq
theorem kg_chk : chk 216 kgToks kgLits (lanes (kgBookW.flatMap u32le)) [] 0 = true := by decide +kernel
theorem kg_lzSteps : lzSteps 216 0 kgToks = 6616 := by decide +kernel

/-- Init, the shared LZ loop, exit, then the A2 table glue (`kgG2Code`, `jal tab`, `j 0x3338`) and `tabCode`. -/
def kgGen2Code : List (BitVec 32) :=
  kgLzInitCode ++ lzCode ++ kgLzExitCode ++ kgG2Code ++ [0x008000ef#32, 0xc49ff06f#32] ++ tabCode

theorem kgGen2Code_length : kgGen2Code.length = 65 := rfl

shrincs_block kgLzInitBlock := symRun {} kgLzInitCode 0x1000#64 7
shrincs_block kgLzExitBlock := symRun {} kgLzExitCode 0x1000#64 3

theorem getD_left8 (M Q : List (BitVec 8)) (j : Nat) (hj : j < M.length) :
    (M ++ Q).getD j 0 = M.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem kg_lz_gen_run {im : Image} (hc : CodeAt im 0x3660#64 kgGen2Code) (s : MachineState)
    (hpc : s.pc = 0x3660#64) (hx2 : s.getReg .x2 = W 0xfffe10) (hD : DataAt kgData 0xfffe10 s) :
    ∃ t, Steps im s 12018 14286 t ∧ t.pc = 0x3338#64 ∧
      DataAt (Sr.Packed.Setup.book 3) 0xfff690 t ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat + 8 ≤ 0xfff690 → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcI : CodeAt im 0x3660#64 kgLzInitCode := CodeAt.sub hc 0 7 (by decide)
  have hcL : CodeAt im 0x367c#64 lzCode := CodeAt.sub hc 7 21 (by decide)
  have hcX : CodeAt im 0x36d0#64 kgLzExitCode := CodeAt.sub hc 28 3 (by decide)
  have hcG : CodeAt im 0x36dc#64 kgG2Code := CodeAt.sub hc 31 4 (by decide)
  have hcT : CodeAt im 0x36f4#64 tabCode := CodeAt.sub hc 37 28 (by decide)
  -- init
  let u := kgLzInitBlock.res.st.toState s (kgLzInitBlock.res.pc.eval s + (0x3660#64 - 0x1000#64))
  have hrI : Steps im s 7 7 u :=
    symRun_reloc kgLzInitBlock (by decide) hcI s hpc (by simp [Result.obligs, kgLzInitBlock.res, Oblig.all])
  have hupc : u.pc = 0x367c#64 := by simp only [u, SymState.toState_pc, kgLzInitBlock.res, E.eval]; rfl
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 0xfffe10 := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval, hx2]
  have hu28 : u.getReg .x28 = BitVec.ofNat 64 (0xfffe10 + 2 * kgToks.length) := by
    rw [kgToks_length]
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 (0xfffe10 + 250) := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 (0xfff690 + 4 * 0 + 0) := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval]
  have hu9 : u.getReg .x9 = BitVec.ofNat 64 (0xfff690 + 4 * 216 + 0) := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval]
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 (4 * 216 - 1) := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get, E.eval, BinOp.eval]
  have hu2 : u.getReg .x2 = W 0xfffe10 := by
    simp only [u, SymState.toState_getReg, kgLzInitBlock.res, RegFile.get]; exact hx2
  have humem : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  clear_value u
  have hust : ∀ i < 62, u.getMem (BitVec.ofNat 64 (0xfffe10 + 8 * i)) =
      bytesToWordLE ((kgData.drop (8 * i)).take 8) := fun i hi => by
    rw [humem]; exact hD i (by rw [kgData_length]; omega)
  have hS1 : kgData = tokHalves kgToks ++ (kgLits ++ List.replicate 6 0 ++ kgDesc) := by
    simp only [kgData, kgStream, List.append_assoc]
  have hS2 : kgData = tokHalves kgToks ++ kgLits ++ (List.replicate 6 0 ++ kgDesc) := by
    simp only [kgData, kgStream, List.append_assoc]
  have hP : (tokHalves kgToks).length = 250 := by rw [tokHalves_length, kgToks_length]
  have hne : kgToks ≠ [] := by
    intro h; have := congrArg List.length h; rw [kgToks_length] at this; simp at this
  have hbB : (kgBookW.flatMap u32le).length = 4 * 216 := by rw [u32s_length, kgBookW_length]
  obtain ⟨t1, hrL, ht1pc, ht1b, ht1m, ht1r, -, -, -⟩ := lz_outer 0x367c#64 hcL (by decide)
    (lanes (kgBookW.flatMap u32le)) 216 0xfff690 (by decide) (lanes_length _ _ hbB) (by decide)
    kgToks kgLits 0 0 0xfffe10 (0xfffe10 + 250) u hne (by decide) (by decide) hupc hu5 hu28 hu6 hu7 hu9 hu11
    (by decide) (.inr ⟨by decide, by decide, by rw [kgToks_length]; decide, by rw [kgLits_length]; decide⟩)
    (by simpa using kg_chk)
    (fun i hi => by
      obtain ⟨e0, e1⟩ := tokHalves_get kgToks i hi
      rw [kgToks_length] at hi
      rw [dw_half u 0xfffe10 62 kgData (by decide) (by decide) hust i (by omega), hS1,
        getD_left8 _ _ _ (by rw [hP]; omega), getD_left8 _ _ _ (by rw [hP]; omega), e0, e1, half_join])
    (fun i hi => by
      rw [kgLits_length] at hi
      rw [show 0xfffe10 + 250 + i = 0xfffe10 + (250 + i) by omega,
        dw_byte u 0xfffe10 62 kgData (by decide) (by decide) hust _ (by omega), hS2,
        show 250 + i = (tokHalves kgToks).length + i by rw [hP],
        getD_mid8 _ _ _ _ (by rw [kgLits_length]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [kgLits_length]; omega)]
      rfl)
    (fun k' j' _ h => by omega)
  rw [kg_lzSteps] at hrL
  have ht1pc' : t1.pc = 0x36d0#64 := by rw [ht1pc]; rfl
  have hB := block_bytes t1 kgBookW 216 0xfff690 kgBookW_length ht1b
  have hbook1 : ∀ j < 108, t1.getMem (BitVec.ofNat 64 (0xfff690 + 8 * j)) =
      bytesToWordLE (((kgBookW.flatMap u32le).drop (8 * j)).take 8) := by
    intro j hj
    rw [getMem_of_bytes t1 _ (by omega) (by omega)]
    intro i hi
    rw [show 0xfff690 + 8 * j + i = 0xfff690 + (8 * j + i) by omega, hB _ (by omega),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_drop]
  have ht12 : t1.getReg .x2 = W 0xfffe10 := by
    rw [ht1r _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu2]
  -- exit: x10, x2
  let v := kgLzExitBlock.res.st.toState t1 (kgLzExitBlock.res.pc.eval t1 + (0x36d0#64 - 0x1000#64))
  have hrX : Steps im t1 3 3 v :=
    symRun_reloc kgLzExitBlock (by decide) hcX t1 ht1pc' (by simp [Result.obligs, kgLzExitBlock.res, Oblig.all])
  have hvpc : v.pc = 0x36dc#64 := by simp only [v, SymState.toState_pc, kgLzExitBlock.res, E.eval]; rfl
  have hv10 : v.getReg .x10 = W 0xfff9f0 := by
    simp only [v, SymState.toState_getReg, kgLzExitBlock.res, RegFile.get, E.eval, BinOp.eval]
  have hv2 : v.getReg .x2 = W 0xffffe0 := by
    simp only [v, SymState.toState_getReg, kgLzExitBlock.res, RegFile.get, E.eval, BinOp.eval, ht12]; rfl
  have hvmem : ∀ q, v.getMem q = t1.getMem q := SymState.memEq_of_nil rfl t1 _
  clear_value v
  -- t5, t6, a2, a3
  let u3 := kgG2Block.res.st.toState v (kgG2Block.res.pc.eval v + (0x36dc#64 - 0x1000#64))
  have hr3 : Steps im v 4 4 u3 := symRun_reloc kgG2Block (by decide) hcG v hvpc trivial
  have hu3_pc : u3.pc = 0x36ec#64 := by simp only [u3, SymState.toState_pc, kgG2Block.res, E.eval]; rfl
  have hu3_pres : RegsPreserved [.x12, .x13, .x30, .x31] v u3 := SymState.regsPreserved rfl v _
  have hu3_mem : ∀ a, u3.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hu3_12 : u3.getReg .x12 = W 42 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_13 : u3.getReg .x13 = W 7 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_30 : u3.getReg .x30 = W 32768 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_31 : u3.getReg .x31 = W 72 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  clear_value u3
  -- jal ra, tab
  have hf1 : fetch im u3 = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hc 35 0x008000ef#32 rfl u3 (by rw [hu3_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 8#21)
  have hu4_pc : u4.pc = 0x36f4#64 := by show u3.pc + signExtend21 8#21 = _; rw [hu3_pc]; rfl
  have hu4_reg : ∀ x, x ≠ .x1 → u4.getReg x = u3.getReg x := fun x hx => by
    simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu4_ra : u4.getReg .x1 = 0x36f0#64 := by
    simp only [u4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu3_pc]; rfl
  have hu4_mem : ∀ a, u4.getMem a = t1.getMem a := fun a => (hu3_mem a).trans (hvmem a)
  have hDd : DataAt kgDesc 0xffffe0 s := by
    have h := FoldGen.dataAt_drop (xs := kgStream) (ys := kgDesc) hD (by rw [kgStream_length])
    rwa [kgStream_length] at h
  have hdesc : ∀ i < 9, (u4.getHalfword (W (0xffffe0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u4.getHalfword (W (0xffffe0 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu4_mem, ht1m _ (Or.inr (by rw [align_toNat (by omega)]; omega)), humem]
    rw [e0, half_of_dataAt hDd (by decide) (by rw [kgDesc_length]; decide) i (by rw [kgDesc_length]; omega),
      kgDesc_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, -⟩ :=
    tab_run hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u4 hu4_pc
      (by rw [hu4_reg .x2 (by decide), hu3_pres .x2 (by decide), hv2])
      (by rw [hu4_reg .x10 (by decide), hu3_pres .x10 (by decide), hv10])
      ((hu4_reg .x12 (by decide)).trans hu3_12) ((hu4_reg .x13 (by decide)).trans hu3_13)
      ((hu4_reg .x30 (by decide)).trans hu3_30) ((hu4_reg .x31 (by decide)).trans hu3_31) hdesc
  have hu5_pc' : u5.pc = 0x36f0#64 := by rw [hu5_pc, hu4_ra]; rfl
  -- j 0x3338
  have hf2 : fetch im u5 = some (.base (.JAL .x0 0x1ffc48#21)) := by
    rw [CodeAt.fetch_at hc 36 0xc49ff06f#32 rfl u5 (by rw [hu5_pc']; rfl)]; rfl
  have hj2 := Steps.of_j hf2
  have hmem5 : ∀ k : Word, k.toNat < 0xfff9f0 → u5.getMem k = t1.getMem k := fun k hk =>
    (hw5.keys k (Or.inl (by omega))).trans (hu4_mem k)
  refine ⟨_, Steps.of_eq ((((((hrI.trans hrL).trans hrX).trans hr3).trans hj1).trans hr5).trans hj2)
    (by unfold tabSteps; norm_num) (by unfold tabCycles; norm_num), by show u5.pc + _ = _; rw [hu5_pc']; rfl,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [kg_book_eq] at hj ⊢
    rw [hbB] at hj
    rw [MachineState.getMem_setPC, hmem5 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hbook1 j (by omega)
  · intro i hi
    rw [MachineState.getMem_setPC, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    rw [MachineState.getMem_setPC, hmem5 k (by omega), ht1m k (.inl hk), humem]

end ShrincsGolfCandidate.S2769.Machine.BootKgLz
