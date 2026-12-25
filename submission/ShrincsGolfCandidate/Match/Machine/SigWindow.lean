-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Load an aligned sliding dictionary for the signer.
-- Copyright 2026 PiHiker. Distributed under the Apache License, Version 2.0.
import ShrincsGolfCandidate.Match.Machine.DpCalls
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.SigWindow

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (read_away split_data data_words)

set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

/-- A byte per output word, six alignment bytes, 375 distinct dictionary
words and an eight-byte alignment pad. For output i the byte indexes the
window beginning with dictionary word floor(i / 8). -/
def cells : List Nat := [
  0x83240302194c0100, 0x8206050449820348, 0x8109080741810681, 0x800c0b0a48800980, 0x7f0f0e0d417f0c7f,
  0x7e121110447e0f7e, 0x7d161514477d127d, 0x7c181719417c167c, 0x7b471b1a467b197b, 0x27471d3c477a1c7a,
  0x1f491e1d45484779, 0x3f78213e7819201f, 0x3777257777232221, 0x3e76287676272625, 0x37752b75752a2928,
  0x3a742f2e742d2c2b, 0x3d7332737331302f, 0x3772437272363533, 0x4771467171454443, 0x32704a7070494847,
  0x4e6f4d6f6f4c4b4a, 0x346e516e6e504f4e, 0x536d506d6d52514d, 0x363b3b6c56555453, 0x583a3a6b18575652,
  0x6a0b5c5b005a5958, 0x695f5e5d30695c2f, 0x6862616028685f68, 0x676564632f676267, 0x6669686728666566,
  0x656c6b6a2b65692b, 0x646f6e6d2e646c64, 0x6371700028636f63, 0x627271012d620062, 0x0e7372232e610361,
  0x752774732c2f2e60, 0x265f775f5f007675, 0x1e5e7a5e5e797877, 0x255d7d5d5d7c7b7a, 0x1e5c80225c7f7e7d,
  0x215b835b5b828180, 0x245a865a5a858483, 0x8a59895959888786, 0x8e588d58588c8b8a, 0x9257915757908f8e,
  0x9656955656949392, 0x9855945555979691, 0x9c232a549b9a9998, 0x9e222953009d9c97, 0x1918a252a1a09f9e,
  0x11a7a6a5a49fa3a2, 0x181dacabaaa9a8a7, 0x11b2b1b0afaeadac, 0x144e18b5b4b315b2, 0x174d17b8b7b614b5,
  0x114c162bb9b81390, 0x164b4b1abab94b32, 0x11109a4a99989796, 0x099f9e9d9c979b9a, 0x1015a4a3a2a1a09f,
  0x0947b7a8a7a611a4, 0x0ca9a8b9b8aba4b7, 0x0f450fbcbbba0cb9, 0x09440ebfbebd0bbc, 0x0e430d22c0bf0a87,
  0x0f424211c1c04229, 0x08079141908f8e8d, 0x00969594938e9291, 0x070c9b9a99989796, 0x003eae9f9e9d089b,
  0x033dadb0afa207ae, 0x069f9ebebdb19abc, 0x003b05c1c0bf02be, 0x053a04c3c2c10100, 0x06390307c4c30001,
  0x04383807c5c4381f, 0xc8c7c6c583270700, 0xc8cecdcccbcac9c8, 0xc8c7cdcccbcac9c8, 0xcccbcad0cfcecdc8,
  0xc5cbcac9c8c7c6c5, 0xcfc4cac9c8c7c6c5, 0xc9c8c7c6c5d1d0cf, 0xc2c8c7c6c5c4c3c2, 0xd3d2d1d0c5c4c3c2,
  0xc2c1c0c6c5c4c3c2, 0xc2c1c0bfc5c4c3c2, 0xd6d5d4d3d2d1c3c2, 0xd6d5dbdad9d8d7d6, 0xdbd5d4dad9d8d7d6,
  0xd3d9d8d7dedddcdb, 0xd3d2d8d7d6d5d4d3, 0xdfdeddd7d6d5d4d3, 0xe6e5e4e3e2e1e0df, 0xe6e5e4e3e2e1e0e6,
  0xebeae9e8e7e6e0df, 0xe0dfdee4e3e2e1e0, 0xe0dfdedde3e2e1e0, 0xe1e0dfebeae9d8d7, 0xe1e0dfdedddcdbe1,
  0xaeadeadedddcdbda, 0xeaecebeaecebeaae, 0xebeae9ebeae9ebea, 0xe9e8eae9e8eae9e8, 0xe8e7e9e8ecebeae9,
  0xe6e8e7e6e8e7e6e8, 0xe7e6e5e7e6e5e7e6, 0xedecebeae4e6e5e4, 0xeeedeceeedeceeed, 0xecebedecebedeceb,
  0xedecebeaecebeaec, 0xe9ebeae9ebeaeeed, 0xeae9e8eae9e8eae9, 0xe8e7e9e8e7e9e8e7, 0xf1f0efeeedece6e8,
  0xeff1f0eff1f0eff1, 0xf0efeef0efeef0ef, 0xf1f0b3eeedefeeed, 0xf2f4f3f2f4f3f2f1, 0xf3f2f1f3f2f1f3f2,
  0xf1f0f2f1f0f2f1f0, 0xb9b8b7f6f5f4f3f2, 0xb7b6b8b7b6b8b7b6, 0xb5b7b6b5b7b6b5b7, 0xf7f6f5f4efb4b6b5,
  0xb5b4b3b5b4b3b5b4, 0xb3b2b4b3b2b4b3b2, 0xedecb2b1b3b2b1b3, 0xb0b2b1b0b2f6f5f4, 0xb1b0afb1b0afb1b0,
  0xafaeb0afaeb0afae, 0x00000000000000af, 0x0000000000ad3320, 0x0000000000b15788, 0x000000480014c954,
  0x00ad332000700000, 0x0000048000000000, 0x00000200000026df, 0x00ad37a000700000, 0x0000000070000200,
  0x00004000000749d0, 0x000001000000093a, 0x00adb7a0007e93a0, 0x0000000060000200, 0x000020000001bae0,
  0x0000008000000356, 0x00ae37a000857f20, 0x0000000050000200, 0x000010000000a020, 0x0000004000000183,
  0x00aeb7a0008a8020, 0x0000000040000200, 0x0000080000004890, 0x00000020000000c9, 0x00af37a0008f0920,
  0x0000000030000200, 0x00000400000025b0, 0x000000000000000a, 0x0000001000000073, 0x00afb7a00093bf20,
  0x0000000020000200, 0x0000020000001590, 0x00b037a000992320, 0x0000000010000200, 0x0000001000000048,
  0x0000020000000d80, 0x000000010000003f, 0x00b137a0009fe320, 0x0000000000000204, 0x0000002000000bd0,
  0x00b157a000abb320, 0x0000000000b0ef60, 0x0000000000b61de8, 0x000000000000000e, 0x0000005a000f7534,
  0x00b0ef6000700000, 0x000005a000000000, 0x000002000000257f, 0x00b0f50000700000, 0x0000000080001200,
  0x00000000000d4000, 0x00004000000707d0, 0x000001000000090f, 0x00b17500007e0fa0, 0x0000000070001200,
  0x000020000001b2d0, 0x000000800000034d, 0x00b1f5000084dae0, 0x0000000060001200, 0x0000100000009e70,
  0x0000003600000180, 0x00b275000089ce60, 0x0000000050001200, 0x0000000000000034, 0x000006c000004800,
  0x00000020000000b8, 0x00b2e100008e4e60, 0x0000000040001200, 0x0000040000002280, 0x0000000000000002,
  0x000000100000006e, 0x0000000000000008, 0x00b3610000929e60, 0x0000000030001200, 0x0000000000000040,
  0x0000000000000010, 0x0000000000000001, 0x0000000000000004, 0x000000000014c954, 0x0000000000000020,
  0x0000000000000080, 0x0000000000000200, 0x0000000000000100, 0x00000000000000c0, 0x0000000000000048,
  0x00000000000f7534, 0x00000200000014a0, 0x0000002000000046, 0x00b3e1000097c660, 0x0000000020001200,
  0x0000040000000d20, 0x0000000000000078, 0x0000000100000046, 0x00b5c100009ded60, 0x0000000020781200,
  0x0000002000000d20, 0x0000000100000051, 0x00b5c200009e5660, 0x0000000010001200, 0x0000002000000f30,
  0x00000000000000f0, 0x0000000100000009, 0x00b5e00000ac9360, 0x0000000010f01200, 0x00000020000001b0,
  0x00b5e20000acae60, 0x0000000000001200, 0x00000000000001e0, 0x0000000000000003, 0x00b61e0000afd860,
  0x0000000003c01100, 0x00000000000e4e00, 0x00b61e0000afe160, 0x0000000000001100, 0x00000000000003c0,
  0x0000000000ad9bc0, 0x0000000000b1b8a8, 0x000000000013e2da, 0x000000500013e2da, 0x00ad9bc000700000,
  0x0000050000000000, 0x0000020000002814, 0x00ada0c000700000, 0x0000000070002200, 0x00004000000783c0,
  0x000001000000095d, 0x00ae20c0007f0780, 0x0000000060002200, 0x000020000001c170, 0x000000800000035b,
  0x00aea0c000860d40, 0x0000000050002200, 0x000010000000a110, 0x0000000000000000, 0x0000003c00000184,
  0x00af20c0008b15c0, 0x0000000040002200, 0x00000780000048c0, 0x00000020000000c3, 0x00af98c0008fa1c0,
  0x0000000030002200, 0x0000040000002490, 0x0000001000000072, 0x00b018c0009433c0, 0x0000000020002200,
  0x0000020000001560, 0x00b098c000998bc0, 0x0000000010002200, 0x00b198c000a04bc0, 0x0000000000002200,
  0x00b1b8c000ac1bc0, 0x0000000000002100, 0x000000000098ec00, 0x0000000000dad288, 0x000000000000000d,
  0x0008000000000001, 0x0098ec0000700000, 0x0040000000000000, 0x0000010000001c5c, 0x00d8ec0000700000,
  0x0000000070003200, 0x0000200000055140, 0x00000080000005dd, 0x00d92c00007aa280, 0x0000000060003200,
  0x0000100000011970, 0x0000002400000222, 0x00d96c00007f0840, 0x0000000050003200, 0x0000048000006660,
  0x00000020000000da, 0x00d9900000823b40, 0x0000000040003200, 0x00000400000028e0, 0x00000010000000a0,
  0x00d9d0000084c940, 0x0000000030003200, 0x0000020000001e00, 0x0000002000000079, 0x00da100000888940,
  0x0000000020003200, 0x00000400000016b0, 0x0000000000000027, 0x0000000100000079, 0x00daac00008bfe10,
  0x0000000020273200, 0x00000020000016b0, 0x0000000000000019, 0x000000010000008c, 0x00daaf20008e3540,
  0x0000000010003200, 0x0000002000001a40, 0x000000000000004e, 0x000000010000000d, 0x00dab8e0009634c0,
  0x00000000104e3200, 0x0000002000000270, 0x0000000000000032, 0x00dabf200096aea0, 0x0000000000003200,
  0x000000000000009c, 0x0000000000000005, 0x00dad2a000982ae0, 0x0000000001383100, 0x00000000000d97c0,
  0x0000000000000064, 0x00dad2a0009859c0, 0x0000000000003100, 0x0000000000000138, 0x0000000000113d1f,
  0x0000000000000050, 0x0000000000700000, 0x00000000009e0000, 0x0000000000000500, 0x0000000000002557,
  0x000000000000021c, 0x00000000009e0500, 0x0000000000070050, 0x0000000000004380, 0x0000000000000178,
  0x0000000000000948, 0x0000000000000140, 0x00000000007e00a0, 0x00000000009e8c00, 0x000000000001bd80,
  0x0000000000002800, 0x00000000000003bc, 0x00000000000000d8, 0x000000000084f6a0, 0x00000000009f2c00,
  0x000000000000b340, 0x0000000000001b00, 0x00000000000000a0, 0x000000000000020b, 0x00000000008a90a0,
  0x0000000000a00400, 0x0000000000006210, 0x0000000000000017, 0x000000000090b1a0, 0x0000000000a00600,
  0x0000000000000450, 0x0000000000913ba0, 0x0000000000a00a00, 0x00000000009177a0, 0x0000000000a01200,
  0x0000000000000400, 0x00000000000000d0, 0x00000000009f4c00, 0x0000000000002700, 0x0000000000000118,
  0x00000000008d00a0, 0x0000000000a0fc00, 0x0000000000003480, 0x0000000000000011, 0x00000000009390a0,
  0x0000000000a10000, 0x0000000000000330, 0x0000000000945ca0, 0x0000000000a10800, 0x000000000094d4a0,
  0x0000000000a11800, 0x0000000000000073, 0x00000000009f8c00, 0x0000000000001590, 0x00000000000000e3,
  0x00000000008fb2a0, 0x0000000000a2ec00, 0x0000000000002a90, 0x00000000009a56a0, 0x0000000000a2f400,
  0x0000000000000300, 0x00000000009bd6a0, 0x0000000000a30400, 0x00000000009c96a0, 0x0000000000a32400,
  0x0001360800000000, 0x0007369800033650, 0x001f3728000f36e0, 0x007f37b8003f3770, 0x007f3650007f3608,
  0x007f36e0007f3698, 0x007f3770007f3728, 0x007f3608007f37b8, 0x007f3698007f3650, 0x007f3728007f36e0,
  0x007f37b8007f3770, 0x00000000007f37b8, 0x000c36e000043698, 0x003c3770001c3728, 0x007d3608007c37b8,
  0x0010372800000000, 0x007037b800303770, 0x0073365000713608, 0x007f36e000773698, 0x00000000007f36e0,
  0x006037b800203770, 0x0063365000613608, 0x006f36e000673698, 0x0080380000000000, 0x0182365001803848,
  0x018e36e001863698, 0x01be3770019e3728, 0x01ff360801fe37b8, 0x01ff369801ff3650, 0x01ff372801ff36e0,
  0x01ff37b801ff3770, 0x01ff365001ff3608, 0x01ff36e001ff3698, 0x01ff377001ff3728, 0x01ff360801ff37b8,
  0x0000000001ff3770, 0x0180380001003848, 0x01983728018836e0, 0x01f837b801b83770, 0x01fb365001f93608,
  0x0200389000000000, 0x0380384802803800, 0x0383365003813608, 0x038f36e003873698, 0x03bf3770039f3728,
  0x03ff360803ff37b8, 0x03ff369803ff3650, 0x03ff372803ff36e0, 0x03ff37b803ff3770, 0x03ff365003ff3608,
  0x03ff36e003ff3698, 0x03ff377003ff3728, 0x0000000003ff36e0, 0x0300384802003890, 0x038836e003803800,
  0x03b8377003983728, 0x03f9360803f837b8, 0x03ff369803fb3650, 0x03c1360803c037b8, 0x03c7369803c33650,
  0x03df372803cf36e0, 0x0000000003ff3698, 0x003f3608003f3770, 0x003f3698003f3650, 0x003f3728003f36e0,
  0x0004369800000000, 0x001c3728000c36e0, 0x003d3608003c3770, 0x000836e000000000, 0x0038377000183728,
  0x003b365000393608, 0x003f36e0003f3698, 0x003f3770003f3728, 0x003f3650003f3608, 0x0020377000000000,
  0x0023365000213608, 0x002f36e000273698, 0x004037b800000000, 0x00c2365000c03800, 0x00ce36e000c63698,
  0x00fe377000de3728, 0x00ff365000ff3608, 0x00ff36e000ff3698, 0x00ff377000ff3728, 0x00d0372800c037b8,
  0x00f1360800f03770, 0x00f7369800f33650, 0x00ff372800ff36e0, 0x00ff360800ff3770, 0x00ff369800ff3650,
  0x0100384800000000, 0x01c03800014037b8, 0x01c3365001c13608, 0x01cf36e001c73698, 0x01ff377001df3728,
  0x01c037b801803800, 0x01cc36e001c43698, 0x01fc377001dc3728, 0x01ff365001fd3608, 0x01f0377001d03728,
  0x01f3365001f13608, 0x01ff36e001f73698, 0x0000000000000000]

theorem cells_len : cells.length = 508 := by decide +kernel

def key (i : Nat) := (extractByte (W (cells.getD (i / 8) 0)) (i % 8)).toNat
def lookup (i : Nat) := cells.getD (132 + i/8 + key i) 0
def src := wordsLE cells
def dst := wordsLE ((List.range 1050).map lookup)

theorem src_len : src.length = 4064 := by rw [src,wordsLE_length,cells_len]
theorem dst_eq : dst = wordsLE ((List.range 1050).map lookup) := rfl
theorem dst_len : dst.length = 8400 := by
  rw [dst_eq,wordsLE_length,List.length_map,List.length_range]

theorem key_lt {i : Nat} (hi : i < 1050) : i/8 + key i < 375 := by
  have h : (List.range 1050).all (fun j => decide (j/8 + key j < 375)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private theorem load_word {s : MachineState} {a : Nat} {r : List Nat}
    (h : DataAt (wordsLE r) a s) (i : Nat) (hi : i < r.length) :
    s.getMem (W (a+8*i)) = W (r.getD i 0) := by
  have hd : r.getD i 0 = r[i] := by simp [List.getD,hi]
  rw [hd]
  have eq : wordsLE r = wordsLE (r.take i) ++
      (bytesLE r[i] 8 ++ wordsLE (r.drop (i+1))) := by
    conv_lhs => rw [← List.take_append_drop i r, List.drop_eq_getElem_cons hi]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  rw [eq] at h
  have l : (wordsLE (r.take i)).length = 8*i := by
    rw [wordsLE_length,List.length_take,min_eq_left hi.le,Nat.mul_comm]
  have r0 := (split_data (b:=a+8*i) h (by rw [l]) (by rw [l];omega)).2
  have b0 := (split_data (b:=a+8*i+8) r0 (by simp [bytesLE]) (by simp [bytesLE])).1
  have t := b0 0 (by simp [bytesLE])
  rw [List.drop_zero,List.take_of_length_le (by simp [bytesLE]),read_word] at t
  exact t

abbrev tape : Nat := 0xffe540
abbrev start : Nat := 0xff2970

private theorem input {s : MachineState} (h : DataAt src tape s)
    {i : Nat} (hi : i < 1050) :
    (s.getByte (W (tape+i))).zeroExtend 64 = W (key i) ∧
      s.getMem (W (tape+1056+8*(i/8) + 8 * key i)) = W (lookup i) := by
  have ha : (W tape).toNat = tape := by decide
  have hb := getByte_aligned_eq s (W tape) (by decide) (i / 8) (i % 8)
    (Nat.mod_lt _ (by decide)) (by rw [ha]; unfold tape; omega)
  have load := load_word (r:=cells) h (i/8) (by rw [cells_len];omega)
  unfold W at hb load ha ⊢
  rw [ha, Nat.div_add_mod, bv_ofNat_add, load] at hb
  constructor
  · rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [key,W,BitVec.zeroExtend,BitVec.toNat_setWidth]
  · rw [show tape+1056+8*(i/8)+8*key i=tape+8*(132+i/8+key i) by omega]
    exact load_word (r:=cells) h _ (by rw [cells_len];have := key_lt hi;omega)


/-- Align the index cursor down to the nearest multiple of eight. The
load adds 1056 bytes to skip the padded indices. -/
def restCode : List (BitVec 32) := [
  0x00381813#32,0xff847893#32,0x01088833#32,0x42083803#32,
  0x0104b023#32,0x00140413#32,0x00848493#32,0xfea410e3#32]
def bodyCode : List (BitVec 32) := 0x00044803#32 :: restCode
shrincs_block restBlock := symRun {} restCode 0x1000#64 9

variable {s t : MachineState} {im : Image} {pc : Word}

structure At (s : MachineState) (i : Nat) : Prop where
  ia : s.getReg .x8 = W (tape+i)
  oa : s.getReg .x9 = W (start+8*i)
  lim : s.getReg .x10 = W (tape+1050)

private theorem index_step {i : Nat} (hc : CodeAt im pc bodyCode)
    (hp : s.pc = pc) (h : At s i) (hi : i < 1050) (ld : DataAt src tape s) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc + 4#64 ∧ At t i ∧
      t.getReg .x16 = W (key i) ∧ t.getReg .x11 = s.getReg .x11 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch im s = some (.base (.LBU .x16 .x8 0#12)) :=
    (CodeAt.fetch_at hc 0 0x00044803#32 rfl s (by simpa using hp)).trans rfl
  have hx : s.getReg .x8 + signExtend12 0#12 = W (tape+i) := by
    rw [h.ia]
    exact BitVec.add_zero _
  have st := Steps.of_lbu hf (by
    rw [hx]
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape MEMORY_BYTES;omega
    · omega)
  rw [hx,(input ld hi).1] at st
  refine ⟨_,st,?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact congrArg (· + 4#64) hp
  · exact h.ia
  · exact h.oa
  · exact h.lim
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (by decide)
  · rfl
  · intro a; rfl

private theorem rest_step {i : Nat} (hc : CodeAt im (pc+4#64) restCode)
    (hp : s.pc = pc + 4#64) (h : At s i) (hi : i < 1050)
    (ix : s.getReg .x16 = W (key i))
    (word : s.getMem (W (tape+1056+8*(i/8) + 8*key i)) = W (lookup i)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if i+1 = 1050 then pc+36#64 else pc) ∧
      At t (i+1) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getMem (W (start+8*i)) = W (lookup i) ∧
      MemEqOutside [(start+8*i,start+8*(i+1))] s t := by
  have aligned : s.getReg .x8 &&& 0xfffffffffffffff8#64 = W (tape+8*(i/8)) := by
    rw [h.ia]
    change alignToDword (W (tape+i)) = _
    apply BitVec.eq_of_toNat_eq
    unfold W tape
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have addr : (s.getReg .x8 &&& 0xfffffffffffffff8#64) +
      (s.getReg .x16 <<< ((3#64).toNat % 64)) + 1056#64 =
      W (tape+1056+8*(i/8)+8*key i) := by
    rw [aligned,ix,BitVec.shiftLeft_eq_mul_twoPow]
    change W (tape+8*(i/8)) + (W (key i) * W 8) + W 1056 = _
    unfold W
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
    congr 1
    omega
  have hl := key_lt hi
  have val : accessValid (W (tape+1056+8*(i/8)+8*key i)) 8 = true := by
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape MEMORY_BYTES
      omega
    · rw [W,bv_ofNat_toNat_of_lt (by unfold tape;omega)]
      unfold tape
      omega
  have out : accessValid (W (start+8*i) + 0#64) 8 = true :=
    safeWord (a:=start+8*i) (off:=0) (by unfold start;omega) (by decide)
      (by unfold start MEMORY_BYTES;omega)
  have run := symRun_reloc restBlock rfl hc s hp (by
    simp only [Result.obligs,restBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.oa,addr,val,out,and_self])
  let q := restBlock.res.pc.eval s + ((pc+4#64)-0x1000#64)
  let t := restBlock.res.st.toState s q
  have step : s.getReg .x8 + 1#64 = W (tape+(i+1)) := by
    rw [h.ia,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have finish : s.getReg .x8 + 1#64 = s.getReg .x10 ↔ i+1=1050 := by
    rw [step,h.lim,← BitVec.toNat_inj]
    unfold W tape
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    omega
  refine ⟨t,run,?_,⟨step,?_,h.lim⟩,rfl,?_,?_⟩
  · dsimp only [t,SymState.toState_pc,q]
    simp only [restBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,finish]
    split_ifs
    · exact bv_reloc_off pc 4#64 4128#64 36#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 4#64 4092#64 0#64 rfl
  · change s.getReg .x9 + 8#64 = _
    rw [h.oa,show start+8*(i+1) = start+8*i+8 by omega]
    exact bv_ofNat_add _ 8
  · rw [show t = restBlock.res.st.toState s q from rfl,SymState.toState_getMem]
    simp only [restBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.oa,addr,
      BitVec.add_zero,if_true,word]
  · rw [show start+8*(i+1) = start+8*i+8 by omega]
    apply region s q .x9 h.oa (len:=8) (by unfold start MEMORY_BYTES;omega)
    intro kv hk
    simp only [restBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

private theorem go (hc : CodeAt im pc bodyCode) (n : Nat) {s : MachineState} {i : Nat}
    (hi : i+n=1050) (hp : s.pc = if i=1050 then pc+36#64 else pc)
    (h : At s i) (ld : DataAt src tape s) :
    ∃ t, Steps im s (9*n) (9*n) t ∧ t.pc = pc+36#64 ∧
      t.getReg .x9 = W 0xff4a40 ∧ t.getReg .x11 = s.getReg .x11 ∧
      (∀ j, i ≤ j → j < 1050 → t.getMem (W (start+8*j)) = W (lookup j)) ∧
      MemEqOutside [(start+8*i,0xff4a40)] s t := by
  induction n generalizing i s with
  | zero =>
    have : i=1050 := by omega
    subst i
    rw [if_pos rfl] at hp
    exact ⟨s,Steps.refl _,hp,h.oa,rfl,fun j hj lt => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    have lt : i < 1050 := by omega
    rw [if_neg (Nat.ne_of_lt lt)] at hp
    obtain ⟨u,su,up,ua,ux,ur,um⟩ := index_step hc hp h lt ld
    have code' : CodeAt im (pc+4#64) restCode := CodeAt.sub hc 1 8 (by decide)
    obtain ⟨v,uv,vp,va,vr,vw,vm⟩ :=
      rest_step code' up ua lt ux ((um _).trans (input ld lt).2)
    have vl : DataAt src tape v := by
      apply DpBoot.keep_data ld
      · intro x l _
        exact (vm x (by simp only [List.forall_mem_singleton]
                        unfold tape at l
                        unfold start
                        omega)).trans (um x)
      · rw [src_len];decide
    obtain ⟨t,vt,tp,td,tr,tw,tm⟩ := ih (i:=i+1) (by omega) vp va vl
    rw [show 9*(n+1)=9+9*n by omega]
    refine ⟨t,(su.trans uv).trans vt,tp,td,tr.trans (vr.trans ur),?_,?_⟩
    · intro j hj lj
      by_cases eq : j=i
      · subst j
        rw [read_away tm (by unfold start MEMORY_BYTES;omega) (by omega)]
        exact vw
      · exact tw j (by omega) lj
    · intro a ha
      simp only [List.forall_mem_singleton] at ha
      exact (tm a (by simp; omega)).trans
        ((vm a (by simp; unfold start at *; omega)).trans (um a))

/-- Restore all four signer books, three search tables, the offer words and both fold tables. -/
theorem run (hc : CodeAt im pc bodyCode) (hp : s.pc = pc)
    (ha : s.getReg .x8 = W tape) (hd : s.getReg .x9 = W start)
    (hl : s.getReg .x10 = W (tape+1050)) (ld : DataAt src tape s) :
    ∃ t, Steps im s 9450 9450 t ∧ t.pc = pc+36#64 ∧
      t.getReg .x9 = W 0xff4a40 ∧ t.getReg .x11 = s.getReg .x11 ∧
      DataAt dst start t ∧ MemEqOutside [(start,0xff4a40)] s t := by
  obtain ⟨t,st,tp,td,tr,tw,tm⟩ := go hc 1050 (s:=s) (i:=0) rfl hp ⟨ha,hd,hl⟩ ld
  refine ⟨t,st,tp,td,tr,?_,?_⟩
  · rw [dst_eq]
    apply data_words
    intro j hj
    rw [List.length_map,List.length_range] at hj
    simp only [List.getElem_map,List.getElem_range]
    exact tw j (Nat.zero_le _) hj
  · exact fun x hx => tm x hx

end ShrincsGolfCandidate.S2769.Machine.SigWindow
