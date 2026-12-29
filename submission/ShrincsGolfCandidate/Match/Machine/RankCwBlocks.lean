-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the 85-word rank generator, its functional model and its basic blocks (RankCwBlocks.lean of PR 996, the packet now from RankCwDigits); adapted to the PR 993 layout.
import ShrincsGolfCandidate.Match.Machine.RankCwDigits
import ShrincsGolfCandidate.Match.Machine.RankBytes
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (split_data)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def packet : List Byte := wordsLE cwCells
theorem packet_len : packet.length = 352 := by rw [packet, wordsLE_length, cwCells_len]
def descWords : List Nat := cwCells.take 6
def weightWords : List Nat := cwCells.drop 6
theorem descWords_len : descWords.length = 6 := by decide +kernel
theorem weightWords_len : weightWords.length = 38 := by decide +kernel
structure BitSt where
  idx : Nat
  buf : BitVec 64
  avail : Nat
  deriving DecidableEq
structure TabDesc where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  E : Nat
  bw : Nat
  bits : Nat
  flags : Nat
  deriving DecidableEq
def decodeDesc (w : Nat) : TabDesc :=
  { c0 := w % 256
    c1 := (w / 2 ^ 8) % 256
    c2 := (w / 2 ^ 16) % 256
    c3 := (w / 2 ^ 24) % 256
    E := (w / 2 ^ 32) % 256
    bw := (w / 2 ^ 40) % 256
    bits := (w / 2 ^ 48) % 256
    flags := (w / 2 ^ 56) % 256 }
def packWord (d0 d1 d2 d3 : Nat) : Cell :=
  BitVec.ofNat 32 (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24)
def nextWtW (wt : List Nat) (td : TabDesc) (bs : BitSt) : Nat × Nat × BitSt :=
  let (refSteps, idx1, buf1, av1) :=
    if bs.avail < td.bits then
      (4, bs.idx + 1, BitVec.ofNat 64 (wt.getD bs.idx 0), 64)
    else
      (1, bs.idx, bs.buf, bs.avail)
  let mask := 2 ^ td.bits - 1
  let w := (buf1.toNat % (mask + 1)) + td.bw
  let buf2 := buf1 >>> td.bits
  let av2 := av1 - td.bits
  (w, refSteps, ⟨idx1, buf2, av2⟩)
def runD2W (wt : List Nat) (td : TabDesc) (d0 d1 rem2 d2 : Nat) : Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let (w, refSteps, bs1) := nextWtW wt td bs
    let word := packWord d0 d1 d2 (rem2 - d2)
    let emitOut := List.replicate w word
    let stepCost := refSteps + 5 + 4 * w + 3
    let (restOut, restSteps, bs2) := runD2W wt td d0 d1 rem2 (d2 + 1) n bs1
    (emitOut ++ restOut, stepCost + restSteps, bs2)
def runD1W (wt : List Nat) (td : TabDesc) (d0 rem1 d1 : Nat) : Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let rem2 := rem1 - d1
    let d2lo := rem2 - td.c3
    let d2hi := min td.c2 rem2
    let loCost := if td.c3 ≤ rem2 then 3 else 4
    let hiCost := if td.c2 < rem2 then 2 else 3
    let (d2Out, d2Steps, bs1) :=
      if d2hi < d2lo then
        ([], 1, bs)
      else
        let (o, s, b) := runD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs
        (o, 8 + s, b)
    let (restOut, restSteps, bs2) := runD1W wt td d0 rem1 (d1 + 1) n bs1
    (d2Out ++ restOut, loCost + hiCost + d2Steps + 2 + restSteps, bs2)
def runD0W (wt : List Nat) (td : TabDesc) (d0 : Nat) : Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let rem1 := td.E - d0
    let d1max := min td.c1 rem1
    let initCost := if td.c1 < rem1 then 4 else 5
    let (d1Out, d1Steps, bs1) := runD1W wt td d0 rem1 0 (d1max + 1) bs
    let (restOut, restSteps, bs2) := runD0W wt td (d0 + 1) n bs1
    (d1Out ++ restOut, initCost + d1Steps + 2 + restSteps, bs2)
def capCells (td : TabDesc) : List Cell :=
  [packWord td.c0 td.c1 td.c2 td.c3, 0x05000904#32, 0#32, 0#32]
def runTabW (wt : List Nat) (w : Nat) (bs : BitSt) : List Cell × Nat × BitSt :=
  let td := decodeDesc w
  let capOut := if td.flags % 2 = 1 then capCells td else []
  let capCost := if td.flags % 2 = 1 then 21 else 13
  let d0max := min td.c0 td.E
  let d0InitCost := if td.c0 < td.E then 3 else 4
  let (d0Out, d0Steps, bs1) := runD0W wt td 0 (d0max + 1) bs
  let padOut := if (td.flags / 2) % 2 = 1 then [0#32] else []
  let padCost := if (td.flags / 2) % 2 = 1 then 4 else 2
  (capOut ++ d0Out ++ padOut, capCost + d0InitCost + d0Steps + padCost + 2, bs1)
def runTabsW (wt : List Nat) : List Nat → BitSt → List Cell × Nat × BitSt
  | [], bs => ([], 0, bs)
  | w :: ws, bs =>
    let (o1, s1, bs1) := runTabW wt w bs
    let (o2, s2, bs2) := runTabsW wt ws bs1
    (o1 ++ o2, s1 + s2, bs2)
abbrev nextWt := nextWtW weightWords
abbrev runD2 := runD2W weightWords
abbrev runD1 := runD1W weightWords
abbrev runD0 := runD0W weightWords
abbrev runTab := runTabW weightWords
abbrev runTabs := runTabsW weightWords
def pd : List Nat := [0x4000800060808,0x4000900060808]
def pw : List Nat := [0x7866666698554457,0x6666666666666666,0xa876668666666666,0x577544446a755556,0x5444654444664444,0x776576446]
def pairPacket := wordsLE pd ++ wordsLE pw
def pr := runTabsW pw pd ⟨0,0#64,0⟩
theorem pair_stats : pr.1.length = 512 ∧ pr.2.1 = 4529 ∧ pr.2.2.idx = 6 := by decide +kernel
theorem paired_data : serial pr.1 = PairedDisk.dataBytes := by decide +kernel
def allResult : List Cell × Nat × BitSt := runTabs descWords ⟨0, 0#64, 0⟩
def expectedCells : List Cell := allResult.1
theorem expected_stats :
    expectedCells.length = 2572 ∧ allResult.2.1 = 23377 ∧ allResult.2.2.idx = 38 := by
  decide +kernel
def part (i : Nat) := (dataSections[i]?.getD (0, [])).2
private theorem slice_eq :
    serial (expectedCells.take 256) = part 7 ∧
    serial ((expectedCells.drop 256).take 256) = part 8 ∧
    serial ((expectedCells.drop 512).take 4) = part 9 ∧
    serial ((expectedCells.drop 516).take 512) = part 10 ∧
    serial ((expectedCells.drop 1028).take 4) = part 11 ∧
    serial ((expectedCells.drop 1032).take 512) = part 12 ∧
    serial ((expectedCells.drop 1544).take 4) = part 13 ∧
    serial ((expectedCells.drop 1548).take 512) = part 14 ∧
    serial (expectedCells.drop 2060) = part 15 := by
  have h0 : serial (expectedCells.take 256) = part 7 := by decide +kernel
  have h1 : serial ((expectedCells.drop 256).take 256) = part 8 := by decide +kernel
  have h2 : serial ((expectedCells.drop 512).take 4) = part 9 := by decide +kernel
  have h3 : serial ((expectedCells.drop 516).take 512) = part 10 := by decide +kernel
  have h4 : serial ((expectedCells.drop 1028).take 4) = part 11 := by decide +kernel
  have h5 : serial ((expectedCells.drop 1032).take 512) = part 12 := by decide +kernel
  have h6 : serial ((expectedCells.drop 1544).take 4) = part 13 := by decide +kernel
  have h7 : serial ((expectedCells.drop 1548).take 512) = part 14 := by decide +kernel
  have h8 : serial (expectedCells.drop 2060) = part 15 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
private theorem list_split9 (xs : List Cell) :
    xs = xs.take 256 ++ (xs.drop 256).take 256 ++ (xs.drop 512).take 4 ++
      (xs.drop 516).take 512 ++ (xs.drop 1028).take 4 ++ (xs.drop 1032).take 512 ++
      (xs.drop 1544).take 4 ++ (xs.drop 1548).take 512 ++ xs.drop 2060 := by
  have step (k m : Nat) (ys : List Cell) : ys.drop k = (ys.drop k).take m ++ ys.drop (k + m) := by
    rw [← List.drop_drop, List.take_append_drop]
  simp only [List.append_assoc]
  rw [← step 1548 512 xs, ← step 1544 4 xs, ← step 1032 512 xs, ← step 1028 4 xs,
      ← step 516 512 xs, ← step 512 4 xs, ← step 256 256 xs, List.take_append_drop]
theorem expected_serial_eq :
    serial expectedCells = part 7 ++ part 8 ++ part 9 ++ part 10 ++ part 11 ++
      part 12 ++ part 13 ++ part 14 ++ part 15 := by
  have hs := slice_eq
  conv_lhs => rw [list_split9 expectedCells]
  simp only [serial, List.flatMap_append]
  change serial _ ++ serial _ ++ serial _ ++ serial _ ++ serial _ ++ serial _ ++ serial _ ++ serial _ ++ serial _ = _
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]
def code : List (BitVec 32) := [
  0x01000437#32, 0xb2040413#32, 0x00ffd4b7#32, 0xf8048493#32, 0x00043283#32, 0x00843303#32, 0xfe54b823#32, 0xfe64bc23#32,
  0x01040413#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32, 0x00044703#32, 0x00144783#32, 0x00244803#32,
  0x00344883#32, 0x00444903#32, 0x00544983#32, 0x00644a03#32, 0x00744b03#32, 0x00100293#32, 0x01429ab3#32, 0xfffa8a93#32,
  0x001b7293#32, 0x02028263#32, 0x00046283#32, 0x0054a023#32, 0x050012b7#32, 0x90428293#32, 0x0054a223#32, 0x0004a423#32,
  0x0004a623#32, 0x01048493#32, 0x00070d13#32, 0x01274463#32, 0x00090d13#32, 0x00000b93#32, 0x41790e33#32, 0x00078d93#32,
  0x01c7c463#32, 0x000e0d93#32, 0x00000c13#32, 0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x00080393#32,
  0x01d84463#32, 0x000e8393#32, 0x0793c063#32, 0x008c1293#32, 0x005bef33#32, 0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32,
  0x01829293#32, 0x005f6f33#32, 0x0146d863#32, 0x0005b603#32, 0x00858593#32, 0x04000693#32, 0x015672b3#32, 0x013282b3#32,
  0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32, 0x00448493#32, 0xfff28293#32, 0xfe029ae3#32, 0x01ff0f33#32,
  0x001c8c93#32, 0xfd93d2e3#32, 0x001c0c13#32, 0xf98dd0e3#32, 0x001b8b93#32, 0xf77d52e3#32, 0x002b7293#32, 0x00028663#32,
  0x0004a023#32, 0x00448493#32, 0x00840413#32, 0xeea414e3#32, 0x00058413#32]
theorem code_len : code.length = 85 := rfl
theorem step_lbu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LBU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (hz : a + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getByte (W a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 1 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LBU rd rs off)) =
      some ((s.setReg rd ((s.getByte (W a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)
theorem step_lwu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LWU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((read s a).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 4 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LWU rd rs off)) =
      some ((s.setReg rd ((read s a).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr, read]
  exact Steps.step hf step (Steps.refl _)
theorem step_sw {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SW rs1 rs2 off))) {a : Nat}
    (addr : s.getReg rs1 + signExtend12 off = W a) (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setWord32 (W a) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 4 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (W a) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)
theorem dataAt_word {s : MachineState} {a : Nat} {ws : List Nat}
    (h : DataAt (wordsLE ws) a s) {i : Nat} (hi : i < ws.length) :
    s.getMem (W (a + 8 * i)) = W (ws.getD i 0) := by
  have hd : ws.getD i 0 = ws[i] := by simp [List.getD, hi]
  rw [hd]
  have eq : wordsLE ws = wordsLE (ws.take i) ++ (bytesLE ws[i] 8 ++ wordsLE (ws.drop (i + 1))) := by
    conv_lhs => rw [← List.take_append_drop i ws, List.drop_eq_getElem_cons hi]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]; rfl
  rw [eq] at h
  have l : (wordsLE (ws.take i)).length = 8 * i := by
    rw [wordsLE_length, List.length_take, min_eq_left hi.le, Nat.mul_comm]
  have r0 := (split_data (b := a + 8 * i) h (by rw [l]) (by rw [l]; omega)).2
  have b0 := (split_data (b := a + 8 * i + 8) r0 (by simp [bytesLE]) (by simp [bytesLE])).1
  have t := b0 0 (by simp [bytesLE])
  rw [List.drop_zero, List.take_of_length_le (by simp [bytesLE]), WDp.read_word] at t
  exact t
theorem dataAt_byte {s : MachineState} {a : Nat} {ws : List Nat}
    (h : DataAt (wordsLE ws) a s) (ha : a % 8 = 0) {i j : Nat}
    (hi : i < ws.length) (hj : j < 8) (hz : a + 8 * i + 8 ≤ MEMORY_BYTES) :
    (s.getByte (W (a + 8 * i + j))).zeroExtend 64 = W ((ws.getD i 0 / 2 ^ (8 * j)) % 256) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hwa : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have h1 := getByte_aligned_eq s (W a) (by rw [hwa]; omega) i j hj (by rw [hwa]; omega)
  rw [hwa, show BitVec.ofNat 64 (a + (8 * i + j)) = W (a + 8 * i + j) by
    simp only [W]; congr 1; omega] at h1
  rw [show W a + BitVec.ofNat 64 (8 * i) = W (a + 8 * i) by simp only [W, BitVec.ofNat_add]] at h1
  rw [h1, dataAt_word h hi]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate,
    BitVec.toNat_ushiftRight, W, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * j) * 2 ^ 8 ∣ 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
  have hmod2 : ws.getD i 0 % 2 ^ 64 % (2 ^ (8 * j) * 2 ^ 8) = ws.getD i 0 % (2 ^ (8 * j) * 2 ^ 8) :=
    Nat.mod_mod_of_dvd _ hpow
  have hmul : j * 8 = 8 * j := Nat.mul_comm j 8
  rw [hmul]
  have hmod : (ws.getD i 0 % 2 ^ 64) / 2 ^ (8 * j) % 2 ^ 8 = (ws.getD i 0 / 2 ^ (8 * j)) % 2 ^ 8 := by
    calc (ws.getD i 0 % 2 ^ 64) / 2 ^ (8 * j) % 2 ^ 8
        = (ws.getD i 0 % 2 ^ 64 % (2 ^ (8 * j) * 2 ^ 8)) / 2 ^ (8 * j) := by rw [Nat.mod_mul_right_div_self]
      _ = (ws.getD i 0 % (2 ^ (8 * j) * 2 ^ 8)) / 2 ^ (8 * j) := by rw [hmod2]
      _ = (ws.getD i 0 / 2 ^ (8 * j)) % 2 ^ 8 := by rw [Nat.mod_mul_right_div_self]
  have hlt1 : (ws.getD i 0 % 2 ^ 64) / 2 ^ (8 * j) % 2 ^ 8 < 2 ^ 64 := by omega
  have hlt2 : (ws.getD i 0 / 2 ^ (8 * j)) % 256 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; exact hmod
theorem dataAt_low32 {s : MachineState} {a : Nat} {ws : List Nat}
    (h : DataAt (wordsLE ws) a s) (ha : a % 8 = 0) {i : Nat}
    (hi : i < ws.length) (hz : a + 8 * i + 8 ≤ MEMORY_BYTES) :
    read s (a + 8 * i) = BitVec.ofNat 32 (ws.getD i 0) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have pt : (W (a + 8 * i)).toNat = a + 8 * i := bv_ofNat_toNat_of_lt (by omega)
  have hal : alignToDword (W (a + 8 * i)) = W (a + 8 * i) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, pt]; omega
  simp only [read, MachineState.getWord32, hal, byteOffset_eq, pt,
    show (a + 8 * i) % 8 / 4 = 0 by omega, dataAt_word h hi, extractWord32,
    Nat.zero_mul, BitVec.ushiftRight_zero, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)
def sl (i n : Nat) : List (BitVec 32) := (code.drop i).take n
shrincs_block bEntry   := symRun {} (sl 0 13)  0x1000#64 14
shrincs_block bEntryCore := symRun {} (sl 2 11) 0x1000#64 12
shrincs_block bMask    := symRun {} (sl 21 5)  0x1000#64 6
shrincs_block bCapMid  := symRun {} (sl 28 2)  0x1000#64 3
shrincs_block bCapEnd  := symRun {} (sl 33 1)  0x1000#64 2
shrincs_block bD0A     := symRun {} (sl 34 2)  0x1000#64 3
shrincs_block bD0B     := symRun {} (sl 36 2)  0x1000#64 3
shrincs_block bD0C     := symRun {} (sl 37 1)  0x1000#64 2
shrincs_block bD1A     := symRun {} (sl 38 3)  0x1000#64 4
shrincs_block bD1B     := symRun {} (sl 41 2)  0x1000#64 3
shrincs_block bD1C     := symRun {} (sl 42 1)  0x1000#64 2
shrincs_block bD2A     := symRun {} (sl 43 3)  0x1000#64 4
shrincs_block bD2B     := symRun {} (sl 46 3)  0x1000#64 4
shrincs_block bD2C     := symRun {} (sl 47 2)  0x1000#64 3
shrincs_block bD2D     := symRun {} (sl 49 2)  0x1000#64 3
shrincs_block bD2E     := symRun {} (sl 50 1)  0x1000#64 2
shrincs_block bD2Word  := symRun {} (sl 51 7)  0x1000#64 8
shrincs_block bRefChk  := symRun {} (sl 58 1)  0x1000#64 2
shrincs_block bRefDo   := symRun {} (sl 59 3)  0x1000#64 4
shrincs_block bReadWt  := symRun {} (sl 62 5)  0x1000#64 6
shrincs_block bEmitAdv := symRun {} (sl 68 3)  0x1000#64 4
shrincs_block bD2Next  := symRun {} (sl 71 3)  0x1000#64 4
shrincs_block bD1Next  := symRun {} (sl 74 2)  0x1000#64 3
shrincs_block bD0Next  := symRun {} (sl 76 2)  0x1000#64 3
shrincs_block bPadChk  := symRun {} (sl 78 2)  0x1000#64 3
shrincs_block bPadAdv  := symRun {} (sl 81 1)  0x1000#64 2
shrincs_block bTabNext := symRun {} (sl 82 2)  0x1000#64 3
shrincs_block bFin     := symRun {} (sl 84 1)  0x1000#64 2
end ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen
