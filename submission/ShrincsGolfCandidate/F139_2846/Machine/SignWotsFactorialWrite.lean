import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialWrite

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

open private append_nat from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def ascProductCode := sign_block_1e00.take 11
private def ascTailCode := (sign_block_1e00.drop 12).take 2

shrincs_block ascProduct := symRun {} ascProductCode 0x1e00#64 11
shrincs_block ascTail := symRun {} ascTailCode 0x1e30#64 2

abbrev ascAcc (s : MachineState) : BitVec 128 := s.getReg .x13 ++ s.getReg .x16

abbrev ascClobbers := [Reg.x5, .x12, .x13, .x16, .x17]
abbrev oddRange (i : Nat) : List (Nat × Nat) := [(0x9000 + 16 * i, 0x9000 + 16 * (i + 1))]

private theorem low32 (n : Nat) (hn : n ≤ 526) :
    (BitVec.ofNat 64 n <<< 32) >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem scale16 (n : Nat) (hn : n ≤ 526) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem asc_product (s : MachineState) (i f : Nat) (v : Word)
    (hi : i ≤ 526) (hf : f ≤ 526) (hpc : s.pc = 0x1e00#64)
    (hiReg : s.getReg .x12 = BitVec.ofNat 64 i) (hfReg : s.getReg .x17 = BitVec.ofNat 64 f)
    (hoBase : s.getReg .x11 = 0x9000#64) (hvBase : s.getReg .x14 = 0xd000#64)
    (hvReg : s.getReg .x10 = v) :
    ∃ t, Steps signImage s 11 20 t ∧ t.pc = 0x1e2c#64 ∧
      t.getReg .x5 + 1024#64 = valAddress i ∧ t.getReg .x10 = v ∧
      ascAcc t = ascAcc s * BitVec.ofNat 128 f ∧ wordAt t (oddAddress i) (ascAcc t) ∧
      RegsPreserved [.x5, .x13, .x16, .x17] s t ∧ MemEqOutside (oddRange i) s t := by
  let t := ascProduct.res.toState s
  have ha : ((s.getReg .x12 <<< 4) + s.getReg .x11) = oddAddress i := by
    rw [hiReg, hoBase, scale16 i hi, BitVec.add_comm, show (0x9000#64 : Word) = BitVec.ofNat 64 0x9000 from rfl,
      bv_ofNat_add]
  have hVal : t.getReg .x5 + 1024#64 = valAddress i := by
    change s.getReg .x12 + s.getReg .x14 + 1024#64 = _
    rw [hiReg, hvBase, BitVec.add_assoc]
    rw [show (0xd000#64 : Word) + 1024#64 = BitVec.ofNat 64 0xd400 from rfl, bv_ofNat_add, Nat.add_comm]
  have valid (d : Nat) (hd : d = 0 ∨ d = 8) :
      accessValid (oddAddress i + BitVec.ofNat 64 d) 8 = true := by
    rw [bv_ofNat_add]
    have hn : (BitVec.ofNat 64 (0x9000 + 16 * i + d)).toNat = 0x9000 + 16 * i + d :=
      bv_ofNat_toNat_of_lt (by rcases hd with rfl | rfl <;> omega)
    apply accessValid_of_nat <;> rw [hn] <;> rcases hd with rfl | rfl <;> (try unfold MEMORY_BYTES) <;> omega
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have ho : ascProduct.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [ascProduct.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h4, ha, BitVec.add_zero]
    · exact valid 8 (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using valid 0 (by decide)
  have hlo : t.getReg .x16 = s.getReg .x16 * BitVec.ofNat 64 f := by
    change s.getReg .x16 * ((s.getReg .x17 <<< 32) >>> 32) = _
    rw [hfReg, low32 f hf]
  have hhi : t.getReg .x13 = rv64_mulhu (s.getReg .x16) (BitVec.ofNat 64 f) + s.getReg .x13 * BitVec.ofNat 64 f := by
    change rv64_mulhu (s.getReg .x16) ((s.getReg .x17 <<< 32) >>> 32) +
      s.getReg .x13 * ((s.getReg .x17 <<< 32) >>> 32) = _
    rw [hfReg, low32 f hf]
  have hfactor : (0#64 ++ BitVec.ofNat 64 f) = BitVec.ofNat 128 f := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega : f < 2 ^ 64), Nat.mod_eq_of_lt (by omega : f < 2 ^ 128)]
  have hProd : ascAcc t = ascAcc s * BitVec.ofNat 128 f := by
    change (t.getReg .x13 ++ t.getReg .x16) = ascAcc s * BitVec.ofNat 128 f
    rw [hhi, hlo]
    simpa [ascAcc, hfactor] using (mul_limbs (s.getReg .x13) (s.getReg .x16) 0#64 (BitVec.ofNat 64 f))
  have hNe : oddAddress i ≠ oddAddress i + 8#64 := by
    intro he
    have hh : oddAddress i + 0#64 = oddAddress i + 8#64 := by simpa only [BitVec.add_zero] using he
    exact (by decide : (0#64 : Word) ≠ 8#64) (word_add_cancel_left hh)
  have hLoMem : t.getMem (oddAddress i) = t.getReg .x16 := by
    simp [t, Result.toState_getMem, Result.toState_getReg, ascProduct.res, E.eval, Addr.eval, memEval, RegFile.get, BinOp.eval,
      ha, hNe]
  have hHiMem : t.getMem (oddAddress i + 8#64) = t.getReg .x13 := by
    simp [t, Result.toState_getMem, Result.toState_getReg, ascProduct.res, E.eval, Addr.eval, memEval, RegFile.get, BinOp.eval, h4, ha]
  refine ⟨t, symRun_sound ascProduct (CodeAt.sub codeAt_sign_block_1e00 0 11 (by decide)) s hpc ho,
    rfl, hVal, hvReg, hProd, ?_, SymState.regsPreserved (st := ascProduct.res.st) rfl s _, ?_⟩
  · unfold wordAt ascAcc
    rw [hLoMem, hHiMem]
  · apply SymState.memEqOutside
    intro kv hk a haOut he
    have hOut := haOut _ (List.mem_singleton_self _)
    rw [he] at hOut
    simp only [ascProduct.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, h4, ha, oddAddress, BitVec.toNat_add,
        BitVec.toNat_ofNat, Prod.fst, Prod.snd] at hOut <;> omega

/-- Write one odd factorial and its valuation and advance the ascending pass. -/
theorem ascending (s : MachineState) (i f : Nat) (v : Word) (hi : i ≤ 526) (hf : f ≤ 526)
    (hpc : s.pc = 0x1e00#64) (hiReg : s.getReg .x12 = BitVec.ofNat 64 i)
    (hfReg : s.getReg .x17 = BitVec.ofNat 64 f) (hoBase : s.getReg .x11 = 0x9000#64)
    (hvBase : s.getReg .x14 = 0xd000#64) (hvReg : s.getReg .x10 = v)
    (hLim : s.getReg .x15 = 527#64) :
    ∃ t, Steps signImage s 14 23 t ∧ t.pc = (if i = 526 then 0x1e38#64 else 0x1de8#64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (i + 1) ∧
      ascAcc t = ascAcc s * BitVec.ofNat 128 f ∧ wordAt t (oddAddress i) (ascAcc t) ∧
      t.getByte (valAddress i) = v.truncate 8 ∧
      RegsPreserved ascClobbers s t ∧
      (∀ a, a ≠ alignToDword (valAddress i) → (∀ r ∈ oddRange i, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      (∀ j, j ≤ 526 → j ≠ i → t.getByte (valAddress j) = s.getByte (valAddress j)) := by
  obtain ⟨u, hsu, huPc, huAddr, huV, huAcc, huOdd, huReg, huMem⟩ :=
    asc_product s i f v hi hf hpc hiReg hfReg hoBase hvBase hvReg
  have huvValid : accessValid (u.getReg .x5 + signExtend12 1024#12) 1 = true := by
    change accessValid (u.getReg .x5 + 1024#64) 1 = true
    rw [huAddr]
    apply accessValid_of_nat <;> simp only [valAddress, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  have huFetch : fetch signImage u = some (.base (.SB .x5 .x10 1024#12)) :=
    CodeAt.fetch_at codeAt_sign_block_1e00 11 _ rfl u huPc
  let w := (u.setByte (u.getReg .x5 + signExtend12 1024#12) ((u.getReg .x10).truncate 8)).setPC (u.pc + 4#64)
  have huw : Steps signImage u 1 1 w := Steps.of_sb huFetch huvValid
  have hwPc : w.pc = 0x1e30#64 := by
    change u.pc + 4#64 = _
    rw [huPc]
    rfl
  let t := ascTail.res.toState w
  have hwt := symRun_sound ascTail (CodeAt.sub codeAt_sign_block_1e00 12 2 (by decide)) w hwPc
    (by simp [Result.obligs, ascTail.res, Oblig.all])
  have htI : t.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
    change u.getReg .x12 + 1#64 = _
    rw [huReg _ (by decide), hiReg]
    exact bv_ofNat_add _ _
  have htPc : t.pc = (if i = 526 then 0x1e38#64 else 0x1de8#64) := by
    change (if CmpOp.eval .ne (t.getReg .x12) (u.getReg .x15) then _ else _) = _
    rw [htI, huReg .x15 (by decide), hLim]
    simp only [E.eval]
    interval_cases i <;> decide
  have htRegs : RegsPreserved [.x12] u t := SymState.regsPreserved (st := ascTail.res.st) rfl w _
  have hMem : t.mem = (u.setByte (valAddress i) (v.truncate 8)).mem := by
    change (u.setByte (u.getReg .x5 + 1024#64) ((u.getReg .x10).truncate 8)).mem = _
    rw [huAddr, huV]
  have htRead (a : Word) (ha : a ≠ alignToDword (valAddress i)) : t.getMem a = u.getMem a := by
    have hEq : t.getMem a = (u.setByte (valAddress i) (v.truncate 8)).getMem a := by
      simp only [MachineState.getMem, hMem]
    rw [hEq, MachineState.setByte, MachineState.getMem_setMem_ne ha]
  have hValNat : (alignToDword (valAddress i)).toNat = (0xd400 + i) / 8 * 8 := by
    rw [alignToDword_toNat, valAddress, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have huOdd' : wordAt t (oddAddress i) (ascAcc t) := by
    unfold wordAt
    have hN0 : (oddAddress i).toNat = 0x9000 + 16 * i := bv_ofNat_toNat_of_lt (by omega)
    have hN1 : (oddAddress i + 8#64).toNat = 0x9000 + 16 * i + 8 := by
      rw [oddAddress, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
    have hn0 : oddAddress i ≠ alignToDword (valAddress i) := by
      intro he; have he' := congrArg BitVec.toNat he; rw [hN0, hValNat] at he'; omega
    have hn1 : oddAddress i + 8#64 ≠ alignToDword (valAddress i) := by
      intro he; have he' := congrArg BitVec.toNat he; rw [hN1, hValNat] at he'; omega
    rw [htRead _ hn0, htRead _ hn1]
    exact huOdd
  refine ⟨t, (hsu.trans huw).trans hwt, htPc, htI, huAcc, huOdd', ?_,
    huReg.trans htRegs (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x),
    fun a ha hout => (htRead a ha).trans (huMem a hout), ?_⟩
  · have hh : t.getByte (valAddress i) = (u.setByte (valAddress i) (v.truncate 8)).getByte (valAddress i) := by
      simp only [MachineState.getByte, MachineState.getMem, hMem]
    exact hh.trans (getByte_setByte_eq _ _ _)
  · intro j hj hne
    have hAddrNe : valAddress j ≠ valAddress i := by
      intro h
      have hh := congrArg BitVec.toNat h
      rw [valAddress, valAddress, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    have hEq : t.getByte (valAddress j) = (u.setByte (valAddress i) (v.truncate 8)).getByte (valAddress j) := by
      simp only [MachineState.getByte, MachineState.getMem, hMem]
    have hByte : u.getByte (valAddress j) = s.getByte (valAddress j) := by
      unfold MachineState.getByte
      rw [huMem (alignToDword (valAddress j)) ?_]
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      rw [alignToDword_toNat, valAddress, bv_ofNat_toNat_of_lt (by omega)]
      simp only [Prod.snd]
      omega
    exact hEq.trans ((getByte_setByte_ne _ _ _ _ hAddrNe).trans hByte)

shrincs_block descStore := symRun {} sign_block_1e58 0x1e58#64 5
shrincs_block descProduct := symRun {} sign_block_1e7c 0x1e7c#64 8

abbrev invAcc (s : MachineState) : BitVec 128 := s.getReg .x13 ++ s.getReg .x10
abbrev descClobbers := [Reg.x10, .x11, .x13, .x14, .x15, .x16]
abbrev invRange (i : Nat) : List (Nat × Nat) := [(0xb200 + 16 * i, 0xb200 + 16 * (i + 1))]

private theorem descending_store (s : MachineState) (i : Nat) (hi : i ≤ 526)
    (hpc : s.pc = 0x1e58#64) (hiReg : s.getReg .x11 = BitVec.ofNat 64 i) (hBase : s.getReg .x12 = 0xb200#64) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x1e6c#64 ∧ t.getReg .x15 = BitVec.ofNat 64 i ∧
      wordAt t (invAddress i) (invAcc s) ∧ RegsPreserved [.x14, .x15] s t ∧
      MemEqOutside (invRange i) s t := by
  let t := descStore.res.toState s
  have ha : ((s.getReg .x11 <<< 4) + s.getReg .x12) = invAddress i := by
    rw [hiReg, hBase, scale16 i hi, BitVec.add_comm, show (0xb200#64 : Word) = BitVec.ofNat 64 0xb200 from rfl,
      bv_ofNat_add]
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have valid (d : Nat) (hd : d = 0 ∨ d = 8) :
      accessValid (invAddress i + BitVec.ofNat 64 d) 8 = true := by
    rw [bv_ofNat_add]
    have hn : (BitVec.ofNat 64 (0xb200 + 16 * i + d)).toNat = 0xb200 + 16 * i + d :=
      bv_ofNat_toNat_of_lt (by rcases hd with rfl | rfl <;> omega)
    apply accessValid_of_nat <;> rw [hn] <;> rcases hd with rfl | rfl <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : descStore.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [descStore.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h4, ha, BitVec.add_zero]
    · exact valid 8 (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using valid 0 (by decide)
  have hNe : invAddress i ≠ invAddress i + 8#64 := by
    intro he
    have hh : invAddress i + 0#64 = invAddress i + 8#64 := by simpa only [BitVec.add_zero] using he
    exact (by decide : (0#64 : Word) ≠ 8#64) (word_add_cancel_left hh)
  refine ⟨t, symRun_sound descStore codeAt_sign_block_1e58 s hpc ho,
    rfl, hiReg, ?_, SymState.regsPreserved (st := descStore.res.st) rfl s _, ?_⟩
  · simp [wordAt, invAcc, t, Result.toState_getMem, descStore.res, E.eval, Addr.eval, memEval, BinOp.eval, h4, ha, hNe]
  · apply SymState.memEqOutside
    intro kv hk a hout he
    have hh := hout _ (List.mem_singleton_self _)
    rw [he] at hh
    simp only [descStore.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h4, ha, invAddress, BitVec.toNat_add,
      BitVec.toNat_ofNat, Prod.fst, Prod.snd] at hh <;> omega

private theorem descending_advance (s : MachineState) (i f : Nat) (hi : 0 < i ∧ i ≤ 526) (hf : f ≤ 526)
    (hpc : s.pc = 0x1e7c#64) (hI : s.getReg .x11 = BitVec.ofNat 64 i) (hF : s.getReg .x14 = BitVec.ofNat 64 f) :
    ∃ t, Steps signImage s 8 17 t ∧ t.pc = (if i = 1 then 0x1e9c#64 else 0x1e58#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (i - 1) ∧ invAcc t = invAcc s * BitVec.ofNat 128 f ∧
      RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ t.mem = s.mem := by
  let t := descProduct.res.toState s
  have hIdx : t.getReg .x11 = BitVec.ofNat 64 (i - 1) := by
    change s.getReg .x11 + 0xffffffffffffffff#64 = _
    rw [← show (-1#64 : Word) = 0xffffffffffffffff#64 from rfl, ← BitVec.sub_eq_add_neg, hI]
    exact bv_ofNat_sub (by omega) (by omega)
  have hLo : t.getReg .x10 = s.getReg .x10 * BitVec.ofNat 64 f := by
    change s.getReg .x10 * ((s.getReg .x14 <<< 32) >>> 32) = _
    rw [hF, low32 f hf]
  have hHi : t.getReg .x13 = rv64_mulhu (s.getReg .x10) (BitVec.ofNat 64 f) + s.getReg .x13 * BitVec.ofNat 64 f := by
    change rv64_mulhu (s.getReg .x10) ((s.getReg .x14 <<< 32) >>> 32) +
      s.getReg .x13 * ((s.getReg .x14 <<< 32) >>> 32) = _
    rw [hF, low32 f hf]
  have hFactor : (0#64 ++ BitVec.ofNat 64 f) = BitVec.ofNat 128 f := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    omega
  have hDone : t.pc = (if i = 1 then 0x1e9c#64 else 0x1e58#64) := by
    have hIdx' : s.getReg .x11 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := hIdx
    simp only [t, descProduct.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval, hIdx']
    have hZ : BitVec.ofNat 64 (i - 1) = 0#64 ↔ i = 1 := by
      constructor
      · intro hh
        have hNat := congrArg BitVec.toNat hh
        rw [bv_ofNat_toNat_of_lt (by omega)] at hNat
        have hZero : (0#64 : Word).toNat = 0 := rfl
        rw [hZero] at hNat
        omega
      · intro h; rw [h]
    by_cases h : i = 1 <;> simp [CmpOp.eval, E.eval, hZ, h]
  refine ⟨t, symRun_sound descProduct codeAt_sign_block_1e7c s hpc
    (by simp [Result.obligs, descProduct.res, Oblig.all]), hDone, hIdx, ?_,
    SymState.regsPreserved (st := descProduct.res.st) rfl s _, rfl⟩
  change (t.getReg .x13 ++ t.getReg .x10) = invAcc s * BitVec.ofNat 128 f
  rw [hHi, hLo]
  simpa [invAcc, hFactor] using mul_limbs (s.getReg .x13) (s.getReg .x10) 0#64 (BitVec.ofNat 64 f)

/-- Publish one inverse factorial and update the descending accumulator. -/
theorem descending (s : MachineState) (i : Nat) (hi : 0 < i ∧ i ≤ 526)
    (hpc : s.pc = 0x1e58#64) (hI : s.getReg .x11 = BitVec.ofNat 64 i) (hBase : s.getReg .x12 = 0xb200#64) :
    ∃ n t, n ≤ 57 ∧ Steps signImage s n (n + 9) t ∧ t.pc = (if i = 1 then 0x1e9c#64 else 0x1e58#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (i - 1) ∧ invAcc t = invAcc s * BitVec.ofNat 128 (parts i).1 ∧
      wordAt t (invAddress i) (invAcc s) ∧ RegsPreserved descClobbers s t ∧ MemEqOutside (invRange i) s t := by
  obtain ⟨u, hsu, huPc, huI, huWord, huReg, huMem⟩ := descending_store s i hi.2 hpc hI hBase
  obtain ⟨k, v, hk, huv, hvPc, hvOdd, hvReg, hvMem⟩ :=
    SignWotsFactorialLoop.descending u 10 i hi.1 hi.2 (by omega) huPc huI
  have hf : (parts i).1 ≤ 526 := by
    have hh : (parts i).1 * 2 ^ (parts i).2 = i := (strip_spec i 10 hi.1 (by omega)).2
    have hp : 0 < 2 ^ (parts i).2 := by positivity
    have hmul := Nat.le_mul_of_pos_right (parts i).1 hp
    omega
  obtain ⟨t, hvt, htPc, htI, htAcc, htReg, htMem⟩ :=
    descending_advance v i (parts i).1 hi hf hvPc
      ((hvReg .x11 (by decide)).trans ((huReg .x11 (by decide)).trans hI)) hvOdd
  have hc : (strip 10 i).2 ≤ 10 := by
    have hAux (f x : Nat) : (strip f x).2 ≤ f := by
      induction f generalizing x with
      | zero => rfl
      | succ f ih =>
        rw [strip]
        split
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.zero_le _
    exact hAux _ _
  have hvAcc : invAcc v = invAcc s := by
    unfold invAcc
    rw [hvReg .x13 (by decide), hvReg .x10 (by decide), huReg .x13 (by decide), huReg .x10 (by decide)]
  refine ⟨5 + k + 8, t, by omega, ((hsu.trans huv).trans hvt).of_eq rfl (by omega), htPc, htI,
    by rw [htAcc, hvAcc], ?_, ?_, ?_⟩
  · simpa only [wordAt, MachineState.getMem, htMem, hvMem] using huWord
  · exact (huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
      (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
  · simpa only [MemEqOutside, MachineState.getMem, htMem, hvMem] using huMem

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialWrite
