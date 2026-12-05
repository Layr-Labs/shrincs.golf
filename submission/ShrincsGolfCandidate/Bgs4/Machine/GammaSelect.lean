import ShrincsGolfCandidate.Bgs4.D180Gamma
import ShrincsGolfCandidate.Bgs4.Machine.Base

namespace ShrincsGolfCandidate.Bgs4.Machine.GammaSelect

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def offset (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

theorem offset_add (base : Word) (i j : Nat) :
    offset base i + BitVec.ofNat 64 (4 * j) = offset base (i + j) := by
  simp only [offset, BitVec.add_assoc, bv_ofNat_add]
  rw [Nat.mul_add]

private theorem relocate (base : Word) (i : Nat) (d : Word) :
    (0x1000#64 + d) + (offset base i - 0x1000#64) = base + (BitVec.ofNat 64 (4 * i) + d) :=
  bv_reloc_pc base _ d

def Clob : List Reg := [.x7, .x10, .x12, .x13, .x14, .x28, .x30, .x31]

private def BitClob : List Reg := [.x10, .x12, .x14, .x28, .x30]

private structure Run (clob : List Reg) (image : Image) (s t : MachineState) (n : Nat) : Prop where
  steps : Steps image s n n t
  regs : RegsPreserved clob s t
  mem : ∀ a, t.getMem a = s.getMem a

private theorem Run.trans {clob : List Reg} {image : Image} {s t u : MachineState} {n m : Nat}
    (h : Run clob image s t n) (h' : Run clob image t u m) : Run clob image s u (n + m) :=
  ⟨h.steps.trans h'.steps, h.regs.trans h'.regs (fun _ x => x) (fun _ x => x),
    fun a => (h'.mem a).trans (h.mem a)⟩

private theorem Run.of_eq {clob : List Reg} {image : Image} {s t : MachineState} {n m : Nat}
    (h : Run clob image s t n) (heq : n = m) : Run clob image s t m := heq ▸ h

private theorem Run.mono {clob clob' : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    (h : Run clob image s t n) (hsub : clob ⊆ clob') : Run clob' image s t n :=
  ⟨h.steps, h.regs.mono hsub, h.mem⟩

private theorem Run.table {clob : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    (h : Run clob image s t n) (ht : SelTableAt s) : SelTableAt t :=
  ht.of_getMem_eq fun a _ => h.mem a

private theorem Run.setReg {clob : List Reg} {image : Image} {s : MachineState} {r : Reg} {v p : Word}
    (h : Steps image s 1 1 ((s.setReg r v).setPC p)) (hr : r ∈ clob) :
    Run clob image s ((s.setReg r v).setPC p) 1 :=
  ⟨h, (setReg_regsPreserved hr s v).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun _ => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

private theorem Run.setPC {clob : List Reg} {image : Image} {s : MachineState} {p : Word}
    (h : Steps image s 1 1 (s.setPC p)) : Run clob image s (s.setPC p) 1 :=
  ⟨h, setPC_regsPreserved clob _ _, fun _ => rfl⟩

private theorem tableAccess (i w : Nat) (hi : i < 2160) (hw : i + w ≤ 2160)
    (hal : (SEL_LO + i) % w = 0) : accessValid (SEL_BASE + BitVec.ofNat 64 i) w = true := by
  apply accessValid_of_nat
  · rw [sel_addr_toNat i hi]
    unfold SEL_LO MEMORY_BYTES at *
    omega
  · rwa [sel_addr_toNat i hi]

private theorem tableByte {s : MachineState} (h : SelTableAt s) (i : Nat) (hi : i < 1808) :
    s.getByte (SEL_BASE + BitVec.ofNat 64 i) = gammaByte i :=
  (h i (by omega)).trans (selData_gamma i hi)

private def frag (i n : Nat) : List (BitVec 32) := (gammaSelectCode.drop i).take n

/-- The two anchor-address instructions run in the caller's free slots. The
    appended body uses the original instruction indices starting at two. -/
private theorem bodySub {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (i len : Nat) (hi : 2 ≤ i) (hlen : i + len ≤ 31) :
    CodeAt image (offset base i) (frag i len) := by
  have hc : (gammaSelectCode.drop 2).length = 29 := rfl
  have hs := CodeAt.sub code (i - 2) len (by rw [hc]; omega)
  have he : 2 + (i - 2) = i := by omega
  rw [offset_add, List.drop_drop, he] at hs
  exact hs

private theorem bodyFetch {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (i : Nat) (hi : 2 ≤ i) (w : BitVec 32)
    (hw : (gammaSelectCode.drop 2)[i - 2]? = some w) (s : MachineState)
    (pc : s.pc = offset base i) : fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at code (i - 2) w hw s
  rw [offset_add, show 2 + (i - 2) = i by omega]
  exact pc

shrincs_block symInitA := symRun {} (frag 4 4) 0x1000#64 5
shrincs_block symInitB := symRun {} (frag 9 4) 0x1000#64 5
shrincs_block symGapInit := symRun {} (frag 13 2) 0x1000#64 3
shrincs_block symCheck := symRun {} (frag 15 1) 0x1000#64 2
shrincs_block symRefillA := symRun {} (frag 16 1) 0x1000#64 2
shrincs_block symRefillB := symRun {} (frag 18 2) 0x1000#64 3
shrincs_block symBitValue := symRun {} (frag 20 5) 0x1000#64 6
shrincs_block symBitZero := symRun {} (frag 25 2) 0x1000#64 3
shrincs_block symBitNonzero := symRun {} (frag 26 1) 0x1000#64 2
shrincs_block symGapFinish := symRun {} (frag 27 3) 0x1000#64 4
shrincs_block symAnchorAddr := symRun {} (frag 0 1) 0x1000#64 2
shrincs_block symAnchorFinish := symRun {} (frag 3 1) 0x1000#64 2

private theorem symRegs {clob : List Reg} {s : MachineState} {p : Word} {r : Result}
    (hr : regFilePreserved clob r.st.regs = true) :
    RegsPreserved clob s (r.st.toState s p) :=
  SymState.regsPreserved hr s p

/-! ### Payload words -/

private theorem packed_bits (a b i : Nat) (hb : b < 2) (hi : i < 32) :
    (((d180GammaPacked >>> (64 * a)) % 2 ^ (8 * 8)) >>> (32 * b)).testBit i =
      (d180GammaPacked >>> (32 * (2 * a + b))).testBit i := by
  have h : 32 * b + i < 64 := by omega
  simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
  congr 1
  omega

private theorem tableWord {s : MachineState} (tab : SelTableAt s) (j : Nat) (hj : 4 * j + 4 ≤ 1808) :
    s.getWord32 (SEL_BASE + BitVec.ofNat 64 (4 * j)) = gammaWord32 j := by
  have hbase : SEL_BASE + BitVec.ofNat 64 (4 * j) =
      (SEL_BASE + BitVec.ofNat 64 (8 * (j / 2))) + BitVec.ofNat 64 (4 * (j % 2)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
    congr 2
    omega
  have hal : (SEL_BASE + BitVec.ofNat 64 (8 * (j / 2))).toNat % 8 = 0 := by
    rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega
  rw [hbase, getWord32_of_getByte (n := 8) s _ (BitVec.ofNat 64 (d180GammaPacked >>> (64 * (j / 2))))
    hal (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega) ?_ (j % 2) (by omega)]
  · apply BitVec.eq_of_toNat_eq
    simp only [gammaWord32, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hi : i < 32
    · simp only [hi, decide_true, Bool.true_and]
      rw [packed_bits (j / 2) (j % 2) i (by omega) hi]
      congr 2
      omega
    · simp [hi]
  · intro i hi
    rw [BitVec.add_assoc, bv_ofNat_add, tableByte tab _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [gammaByte, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 8
    · have h : 8 * i + b < 64 := by omega
      simp only [hb, decide_true, Bool.true_and, h]
      congr 1
      omega
    · simp [hb]

private theorem wordAddr (q : Word) (hok : gammaWordOk q = true) :
    q + SEL_BASE + signExtend12 244#12 = SEL_BASE + BitVec.ofNat 64 (4 * ((244 + q.toNat) / 4)) := by
  simp only [gammaWordOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  have h244 : signExtend12 244#12 = BitVec.ofNat 64 244 := by rfl
  have hq : BitVec.ofNat 64 q.toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h244, show 4 * ((244 + q.toNat) / 4) = q.toNat + 244 by omega, ← bv_ofNat_add, hq,
    BitVec.add_comm q SEL_BASE, BitVec.add_assoc]

private theorem wordAccess (q : Word) (hok : gammaWordOk q = true) :
    accessValid (q + SEL_BASE + signExtend12 244#12) 4 = true := by
  have hok' := hok
  simp only [gammaWordOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
  rw [wordAddr q hok]
  exact tableAccess _ 4 (by omega) (by omega) (by unfold SEL_LO; omega)

private theorem wordLoad {s : MachineState} (tab : SelTableAt s) (q : Word) (hok : gammaWordOk q = true) :
    (s.getWord32 (q + SEL_BASE + signExtend12 244#12)).zeroExtend 64 = gammaWordAt q := by
  have hok' := hok
  simp only [gammaWordOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
  rw [wordAddr q hok, tableWord tab _ (by omega)]
  rfl

/-! ### One bit of the gap loop -/

/-- `[15..20)`: the sentinel check and, when only the sentinel is left, the refill. -/
private theorem fetchStep {image : Image} {base q w : Word} {s : MachineState}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (hpc : s.pc = offset base 15)
    (hq : s.getReg .x28 = q + SEL_BASE) (hw : s.getReg .x30 = w) (h1 : s.getReg .x13 = 1#64)
    (hbase : s.getReg .x2 = SEL_BASE) (htab : SelTableAt s)
    (hok : gammaWordOk (gammaQ q w) = true) :
    ∃ t, Run [.x12, .x28, .x30] image s t (if w = 1#64 then 5 else 1) ∧ t.pc = offset base 20 ∧
      t.getReg .x28 = gammaQ q w + SEL_BASE ∧ t.getReg .x30 = gammaW q w := by
  unfold gammaQ gammaW at *
  have subC : CodeAt image (offset base 15) (frag 15 1) := bodySub code 15 1 (by decide) (by decide)
  have st1 := symRun_reloc symCheck rfl subC s hpc trivial
  set s1 := symCheck.res.st.toState s (symCheck.res.pc.eval s + (offset base 15 - 0x1000#64))
  have run1 : Run [] image s s1 1 :=
    ⟨st1, symRegs (r := symCheck.res) rfl, SymState.memEq_of_nil (st := symCheck.res.st) rfl s _⟩
  have pc1 : s1.pc = (if w = 1#64 then offset base 16 else offset base 20) := by
    simp only [s1, SymState.toState_pc, symCheck.res, E.eval, BinOp.eval, CmpOp.eval, hw, h1]
    by_cases hz : w = 1#64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 15 4#64
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte]
      exact relocate base 15 20#64
  have q1 : s1.getReg .x28 = q + SEL_BASE := (run1.regs .x28 (by decide)).trans hq
  have w1 : s1.getReg .x30 = w := (run1.regs .x30 (by decide)).trans hw
  by_cases hz : w = 1#64
  · simp only [hz, if_true] at hok pc1 ⊢
    have subA : CodeAt image (offset base 16) (frag 16 1) := bodySub code 16 1 (by decide) (by decide)
    have st2 := symRun_reloc symRefillA rfl subA s1 pc1 trivial
    set s2 := symRefillA.res.st.toState s1 (symRefillA.res.pc.eval s1 + (offset base 16 - 0x1000#64))
    have run2 : Run [.x12, .x28, .x30] image s1 s2 1 :=
      ⟨st2, symRegs (r := symRefillA.res) rfl, SymState.memEq_of_nil (st := symRefillA.res.st) rfl s1 _⟩
    have pc2 : s2.pc = offset base 17 := relocate base 16 4#64
    have q2 : s2.getReg .x28 = (q + 4#64) + SEL_BASE := by
      simp only [s2, SymState.toState_getReg, symRefillA.res, RegFile.get, E.eval, BinOp.eval, q1]
      ac_rfl
    have fetch2 : fetch image s2 = some (.base (.LWU .x30 .x28 244#12)) := by
      rw [bodyFetch code 17 (by decide) _ (by rfl) s2 pc2]
      rfl
    have st3 := Steps.of_lwu fetch2 (by rw [q2]; exact wordAccess _ hok)
    set s3 := (s2.setReg .x30 ((s2.getWord32 (s2.getReg .x28 + signExtend12 244#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have run3 : Run [.x12, .x28, .x30] image s2 s3 1 := Run.setReg st3 (by decide)
    have pc3 : s3.pc = offset base 18 := by
      change s2.pc + 4#64 = _
      rw [pc2]
      exact offset_add base 17 1
    have tab2 : SelTableAt s2 := run2.table (run1.table htab)
    have w3 : s3.getReg .x30 = gammaWordAt (q + 4#64) := by
      change ((s2.setReg .x30 _).setPC _).getReg .x30 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), q2, wordLoad tab2 _ hok]
    have q3 : s3.getReg .x28 = (q + 4#64) + SEL_BASE := by
      change ((s2.setReg .x30 _).setPC _).getReg .x28 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x30 .x28 _ (by decide), q2]
    have one3 : s3.getReg .x13 = 1#64 := by
      change ((s2.setReg .x30 _).setPC _).getReg .x13 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x30 .x13 _ (by decide)]
      exact (run2.regs .x13 (by decide)).trans ((run1.regs .x13 (by decide)).trans h1)
    have subB : CodeAt image (offset base 18) (frag 18 2) := bodySub code 18 2 (by decide) (by decide)
    have st4 := symRun_reloc symRefillB rfl subB s3 pc3 trivial
    set s4 := symRefillB.res.st.toState s3 (symRefillB.res.pc.eval s3 + (offset base 18 - 0x1000#64))
    have run4 : Run [.x12, .x30] image s3 s4 2 :=
      ⟨st4, symRegs (r := symRefillB.res) rfl, SymState.memEq_of_nil (st := symRefillB.res.st) rfl s3 _⟩
    refine ⟨s4, (((run1.mono (by simp)).trans run2).trans run3).trans (run4.mono (by intro r; cases r <;> decide)), relocate base 18 8#64,
      (run4.regs .x28 (by decide)).trans q3, ?_⟩
    simp only [s4, SymState.toState_getReg, symRefillB.res, RegFile.get, E.eval, BinOp.eval, w3, one3]
    rfl
  · simp only [hz, if_false] at hok pc1 ⊢
    exact ⟨s1, run1.mono (by simp), pc1, q1, w1⟩

/-- `[20..27)`: shift one bit into the accumulator and test the leading-zero marker. -/
private theorem valueStep {image : Image} {base w a m : Word} {s : MachineState}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (hpc : s.pc = offset base 20)
    (hw : s.getReg .x30 = w) (ha : s.getReg .x10 = a) (hm : s.getReg .x14 = m) :
    ∃ t, Run [.x10, .x12, .x14, .x30] image s t (if gammaA a w = 0#64 then 7 else 6) ∧
      t.pc = (if BitVec.ult (gammaA a w) (gammaM (gammaA a w) m) then offset base 15 else offset base 27) ∧
      t.getReg .x30 = w >>> 1 ∧ t.getReg .x10 = gammaA a w ∧ t.getReg .x14 = gammaM (gammaA a w) m := by
  set a' := gammaA a w with ha'
  set m' := gammaM a' m with hm'
  have subV : CodeAt image (offset base 20) (frag 20 5) := bodySub code 20 5 (by decide) (by decide)
  have st1 := symRun_reloc symBitValue rfl subV s hpc trivial
  set s1 := symBitValue.res.st.toState s (symBitValue.res.pc.eval s + (offset base 20 - 0x1000#64))
  have run1 : Run [.x10, .x12, .x14, .x30] image s s1 5 :=
    ⟨st1, symRegs (r := symBitValue.res) rfl, SymState.memEq_of_nil (st := symBitValue.res.st) rfl s _⟩
  have a1 : s1.getReg .x10 = a' := by
    simp only [s1, SymState.toState_getReg, symBitValue.res, RegFile.get, E.eval, BinOp.eval, hw, ha]
    rfl
  have w1 : s1.getReg .x30 = w >>> 1 := by
    simp only [s1, SymState.toState_getReg, symBitValue.res, RegFile.get, E.eval, BinOp.eval, hw]
    rfl
  have m1 : s1.getReg .x14 = m :=
    (SymState.regsPreserved (st := symBitValue.res.st) (clob := [.x10, .x12, .x30]) rfl s _ .x14 (by decide)).trans hm
  have pc1 : s1.pc = (if a' = 0#64 then offset base 25 else offset base 26) := by
    simp only [s1, SymState.toState_pc, symBitValue.res, E.eval, BinOp.eval, CmpOp.eval, hw, ha]
    change (if (a' != 0#64) = true then 0x1018#64 else 0x1014#64) + (offset base 20 - 0x1000#64) = _
    by_cases hz : a' = 0#64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 20 20#64
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte]
      exact relocate base 20 24#64
  by_cases hz : a' = 0#64
  · have subZ : CodeAt image (offset base 25) (frag 25 2) := bodySub code 25 2 (by decide) (by decide)
    have st2 := symRun_reloc symBitZero rfl subZ s1 (by simpa only [hz, if_true] using pc1) trivial
    set s2 := symBitZero.res.st.toState s1 (symBitZero.res.pc.eval s1 + (offset base 25 - 0x1000#64))
    have run2 : Run [.x10, .x12, .x14, .x30] image s1 s2 2 :=
      ⟨st2, symRegs (r := symBitZero.res) rfl, SymState.memEq_of_nil (st := symBitZero.res.st) rfl s1 _⟩
    have mm : m' = m <<< 1 := if_pos hz
    refine ⟨s2, (run1.trans run2).of_eq (by simp only [hz, if_true]), ?_, ?_, ?_, ?_⟩
    · simp only [s2, SymState.toState_pc, symBitZero.res, E.eval, BinOp.eval, CmpOp.eval, a1, m1, mm]
      change (if BitVec.ult a' (m <<< 1) = true then 0xfd8#64 else 0x1008#64) +
        (offset base 25 - 0x1000#64) = (if BitVec.ult a' (m <<< 1) = true then _ else _)
      by_cases h : BitVec.ult a' (m <<< 1) = true
      · simp only [h, ↓reduceIte]
        exact relocate base 25 0xffffffffffffffd8#64
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact relocate base 25 8#64
    · exact (SymState.regsPreserved (st := symBitZero.res.st) (clob := [.x14]) rfl s1 _ .x30 (by decide)).trans w1
    · exact (SymState.regsPreserved (st := symBitZero.res.st) (clob := [.x14]) rfl s1 _ .x10 (by decide)).trans a1
    · simp only [s2, SymState.toState_getReg, symBitZero.res, RegFile.get, E.eval, BinOp.eval, m1, mm]
      rfl
  · have subN : CodeAt image (offset base 26) (frag 26 1) := bodySub code 26 1 (by decide) (by decide)
    have st2 := symRun_reloc symBitNonzero rfl subN s1 (by simpa only [hz, if_false] using pc1) trivial
    set s2 := symBitNonzero.res.st.toState s1 (symBitNonzero.res.pc.eval s1 + (offset base 26 - 0x1000#64))
    have run2 : Run [] image s1 s2 1 :=
      ⟨st2, symRegs (r := symBitNonzero.res) rfl, SymState.memEq_of_nil (st := symBitNonzero.res.st) rfl s1 _⟩
    have mm : m' = m := if_neg hz
    refine ⟨s2, (run1.trans (run2.mono (by simp))).of_eq (by simp only [hz, if_false]), ?_,
      (run2.regs .x30 (by decide)).trans w1, (run2.regs .x10 (by decide)).trans a1,
      (run2.regs .x14 (by decide)).trans (m1.trans mm.symm)⟩
    simp only [s2, SymState.toState_pc, symBitNonzero.res, E.eval, BinOp.eval, CmpOp.eval, a1, m1, mm]
    change (if BitVec.ult a' m = true then 0xfd4#64 else 0x1004#64) +
      (offset base 26 - 0x1000#64) = (if BitVec.ult a' m = true then _ else _)
    by_cases h : BitVec.ult a' m = true
    · simp only [h, ↓reduceIte]
      exact relocate base 26 0xffffffffffffffd4#64
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 26 4#64

/-- One full iteration of the gap loop, from `[15]` back to `[15]` or out to `[27]`. -/
private theorem bitStep {image : Image} {base q w a m : Word} {s : MachineState}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (hpc : s.pc = offset base 15)
    (hq : s.getReg .x28 = q + SEL_BASE) (hw : s.getReg .x30 = w) (ha : s.getReg .x10 = a)
    (hm : s.getReg .x14 = m) (h1 : s.getReg .x13 = 1#64)
    (hbase : s.getReg .x2 = SEL_BASE) (htab : SelTableAt s)
    (hok : gammaWordOk (gammaQ q w) = true) :
    ∃ t, Run BitClob image s t (gammaCost w (gammaA a (gammaW q w))) ∧
      t.pc = (if BitVec.ult (gammaA a (gammaW q w)) (gammaM (gammaA a (gammaW q w)) m)
        then offset base 15 else offset base 27) ∧
      t.getReg .x28 = gammaQ q w + SEL_BASE ∧ t.getReg .x30 = gammaW q w >>> 1 ∧
      t.getReg .x10 = gammaA a (gammaW q w) ∧
      t.getReg .x14 = gammaM (gammaA a (gammaW q w)) m ∧ t.getReg .x13 = 1#64 := by
  obtain ⟨u, runU, pcU, qU, wU⟩ := fetchStep code hpc hq hw h1 hbase htab hok
  obtain ⟨t, runT, pcT, wT, aT, mT⟩ := valueStep (a := a) (m := m) code pcU wU
    ((runU.regs .x10 (by decide)).trans ha) ((runU.regs .x14 (by decide)).trans hm)
  refine ⟨t, ((runU.mono (by intro r; cases r <;> decide)).trans (runT.mono (by intro r; cases r <;> decide))).of_eq ?_,
    pcT, (runT.regs .x28 (by decide)).trans qU, wT, aT, mT,
    (runT.regs .x13 (by decide)).trans ((runU.regs .x13 (by decide)).trans h1)⟩
  unfold gammaCost gammaA gammaW
  split <;> split <;> rfl

private theorem readLoop {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) (fuel : Nat)
    {s : MachineState} {q w a m : Word} {g : GammaGap}
    (read : gammaRead fuel q w a m = some g)
    (pc : s.pc = offset base 15)
    (hq : s.getReg .x28 = q + SEL_BASE) (hw : s.getReg .x30 = w) (ha : s.getReg .x10 = a)
    (hm : s.getReg .x14 = m) (h1 : s.getReg .x13 = 1#64)
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Run BitClob image s t g.cost ∧ t.pc = offset base 27 ∧
      t.getReg .x28 = g.q + SEL_BASE ∧ t.getReg .x30 = g.w ∧ t.getReg .x10 = g.value ∧
      t.getReg .x13 = 1#64 := by
  induction fuel generalizing s q w a m g with
  | zero => simp [gammaRead] at read
  | succ fuel ih =>
    rw [gammaRead] at read
    split at read
    · rename_i hok
      obtain ⟨u, run, upc, uq, uw, ua, um, u1⟩ := bitStep code pc hq hw ha hm h1 hbase tab hok
      split at read
      · rename_i hlt
        rw [Option.map_eq_some_iff] at read
        obtain ⟨mid, hmid, rfl⟩ := read
        rw [if_pos hlt] at upc
        obtain ⟨t, hrun, hpc, htq, htw, hta, ht1⟩ := ih hmid upc uq uw ua um u1
          ((run.regs .x2 (by decide)).trans hbase) (run.table tab)
        exact ⟨t, run.trans hrun, hpc, htq, htw, hta, ht1⟩
      · rename_i hlt
        rw [Option.some.injEq] at read
        subst g
        rw [if_neg hlt] at upc
        exact ⟨u, run, upc, uq, uw, ua, u1⟩
    · simp at read

private theorem dec (n : Nat) (hn : n < 88) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
  bv_ofNat_add_neg1 (by omega)

private theorem word_nonzero {n : Nat} (hn : n < 88) (hpos : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  apply hpos
  have hn' := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at hn'

private theorem advanceRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {n : Nat} (hn : n + 1 < 88)
    {s : MachineState} {c out : GammaCursor}
    (advance : gammaAdvance c = some out)
    (pc : s.pc = offset base 13) (hq : s.getReg .x28 = c.q + SEL_BASE) (hw : s.getReg .x30 = c.w)
    (rank : s.getReg .x7 = c.rank) (h1 : s.getReg .x13 = 1#64)
    (count : s.getReg .x31 = BitVec.ofNat 64 (n + 1))
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Run Clob image s t (out.cost - c.cost) ∧ c.cost ≤ out.cost ∧
      t.pc = (if n = 0 then offset base 30 else offset base 13) ∧
      t.getReg .x28 = out.q + SEL_BASE ∧ t.getReg .x30 = out.w ∧ t.getReg .x7 = out.rank ∧
      t.getReg .x13 = 1#64 ∧ t.getReg .x31 = BitVec.ofNat 64 n := by
  rw [gammaAdvance, Option.map_eq_some_iff] at advance
  obtain ⟨g, read, rfl⟩ := advance
  have subI : CodeAt image (offset base 13) (frag 13 2) := bodySub code 13 2 (by decide) (by decide)
  have st1 := symRun_reloc symGapInit rfl subI s pc trivial
  set s1 := symGapInit.res.st.toState s (symGapInit.res.pc.eval s + (offset base 13 - 0x1000#64))
  have run1 : Run [.x10, .x14] image s s1 2 :=
    ⟨st1, symRegs (r := symGapInit.res) rfl, SymState.memEq_of_nil (st := symGapInit.res.st) rfl s _⟩
  have pc1 : s1.pc = offset base 15 := relocate base 13 8#64
  obtain ⟨s2, run2, pc2, q2, w2, val2, one2⟩ :=
    readLoop code 21 read pc1 ((run1.regs .x28 (by decide)).trans hq) ((run1.regs .x30 (by decide)).trans hw)
      (by simp only [s1, SymState.toState_getReg, symGapInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [s1, SymState.toState_getReg, symGapInit.res, RegFile.get, E.eval, BinOp.eval])
      ((run1.regs .x13 (by decide)).trans h1)
      ((run1.regs .x2 (by decide)).trans hbase) (run1.table tab)
  have rank2 := (run2.regs .x7 (by decide)).trans ((run1.regs .x7 (by decide)).trans rank)
  have count2 := (run2.regs .x31 (by decide)).trans ((run1.regs .x31 (by decide)).trans count)
  have subF : CodeAt image (offset base 27) (frag 27 3) := bodySub code 27 3 (by decide) (by decide)
  have st3 := symRun_reloc symGapFinish rfl subF s2 pc2 trivial
  set s3 := symGapFinish.res.st.toState s2 (symGapFinish.res.pc.eval s2 + (offset base 27 - 0x1000#64))
  have run3 : Run [.x7,.x31] image s2 s3 3 :=
    ⟨st3, symRegs (r := symGapFinish.res) rfl, SymState.memEq_of_nil (st := symGapFinish.res.st) rfl s2 _⟩
  have r1 : Run Clob image s s1 2 := run1.mono (by intro r; cases r <;> decide)
  have r2 : Run Clob image s1 s2 g.cost := run2.mono (by intro r; cases r <;> decide)
  have r3 : Run Clob image s2 s3 3 := run3.mono (by intro r; cases r <;> decide)
  refine ⟨s3, ((r1.trans r2).trans r3).of_eq (by dsimp; omega), by dsimp; omega,
    ?_, (run3.regs .x28 (by decide)).trans q2, (run3.regs .x30 (by decide)).trans w2, ?_,
    (run3.regs .x13 (by decide)).trans one2, ?_⟩
  · simp only [s3, SymState.toState_pc, symGapFinish.res, E.eval, BinOp.eval, CmpOp.eval, count2, dec n (by omega)]
    by_cases hz : n = 0
    · subst n
      simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 27 12#64
    · simp only [hz, bne_iff_ne.mpr (word_nonzero (by omega) hz), ↓reduceIte]
      exact relocate base 27 0xffffffffffffffc8#64
  · simp only [s3, SymState.toState_getReg, symGapFinish.res, RegFile.get, E.eval, BinOp.eval, val2, rank2]
  · simp only [s3, SymState.toState_getReg, symGapFinish.res, RegFile.get, E.eval, BinOp.eval, count2, dec n (by omega)]

private theorem walkRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) (n : Nat) (hn : n < 88)
    {s : MachineState} {c out : GammaCursor}
    (walk : gammaWalk n c = some out)
    (pc : s.pc = (if n = 0 then offset base 30 else offset base 13))
    (hq : s.getReg .x28 = c.q + SEL_BASE) (hw : s.getReg .x30 = c.w)
    (rank : s.getReg .x7 = c.rank) (h1 : s.getReg .x13 = 1#64)
    (count : s.getReg .x31 = BitVec.ofNat 64 n)
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Run Clob image s t (out.cost - c.cost) ∧ c.cost ≤ out.cost ∧
      t.pc = offset base 30 ∧ t.getReg .x7 = out.rank := by
  induction n generalizing s c out with
  | zero =>
    rw [gammaWalk, Option.some.injEq] at walk
    subst out
    exact ⟨s, ⟨by simpa using Steps.refl s, RegsPreserved.refl _ _, fun _ => rfl⟩,
      le_rfl, pc, rank⟩
  | succ n ih =>
    rw [gammaWalk, Option.bind_eq_some_iff] at walk
    obtain ⟨mid, hmid, hout⟩ := walk
    obtain ⟨u, hrun, hcost, hpc, hq', hw', hr, h1', hn'⟩ :=
      advanceRun code hn hmid (by simpa using pc) hq hw rank h1 count hbase tab
    obtain ⟨t, hrun', hcost', hpc', hr'⟩ :=
      ih (by omega) hout hpc hq' hw' hr h1' hn' ((hrun.regs .x2 (by decide)).trans hbase) (hrun.table tab)
    exact ⟨t, (hrun.trans hrun').of_eq (by omega), by omega, hpc', hr'⟩



/-- A naturally aligned halfword is its two bytes in little-endian order. -/
theorem getHalfword_toNat_bytes (s : MachineState) (a : Word) (ha : a.toNat % 2 = 0) :
    (s.getHalfword a).toNat = (s.getByte a).toNat + 256 * (s.getByte (a + 1#64)).toNat := by
  have hlt := a.isLt
  have h1 : (a.toNat + 1) % 2 ^ 64 = a.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  have hal : alignToDword (a + 1#64) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, h1]
    omega
  have hbo : byteOffset (a + 1#64) = byteOffset a + 1 := by
    rw [byteOffset_eq, byteOffset_eq, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, h1]; omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [hal, hbo, byteOffset_eq]
  generalize s.getMem (alignToDword a) = w
  simp only [extractHalfword, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb : a.toNat % 8 / 2 * 16 = a.toNat % 8 * 8 := by omega
  rw [hb, show (a.toNat % 8 + 1) * 8 = a.toNat % 8 * 8 + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (a.toNat % 8 * 8) = x
  omega

private theorem tableHalfword {s : MachineState} (tab : SelTableAt s) (i : Nat)
    (hi : i + 2 ≤ 1808) (hal : i % 2 = 0) :
    s.getHalfword (SEL_BASE + BitVec.ofNat 64 i) = gammaHalfword i := by
  apply BitVec.eq_of_toNat_eq
  rw [getHalfword_toNat_bytes s _ (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega)]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1]
  rw [tableByte tab i (by omega), tableByte tab (i + 1) (by omega)]
  rw [gammaHalfword, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (gammaByte i).isLt,
    Nat.shiftLeft_eq]
  omega

/-- Loads the anchor's bit position and leaves the anchor address in x7. -/
theorem prepareAnchor {image : Image} {base : Word}
    (code : CodeAt image base (frag 0 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = base) (block : s.getReg .x7 = BitVec.ofNat 64 (4 * (k / 88)))
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = offset base 2 ∧
      t.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 88)) ∧
      t.getReg .x28 = gammaAnchorPos (k / 88) ∧
      RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let i := 4 * (k / 88)
  have subA : CodeAt image (offset base 0) (frag 0 1) := CodeAt.sub code 0 1 (by decide)
  have st1 := symRun_reloc symAnchorAddr rfl subA s (by simpa [offset] using pc) trivial
  set s1 := symAnchorAddr.res.st.toState s (symAnchorAddr.res.pc.eval s + (offset base 0 - 0x1000#64))
  have run1' : Run [.x7] image s s1 1 :=
    ⟨st1, symRegs (r := symAnchorAddr.res) rfl, SymState.memEq_of_nil (st := symAnchorAddr.res.st) rfl s _⟩
  have run1 : Run [.x7, .x28] image s s1 1 := run1'.mono (by intro r; cases r <;> decide)
  have pc1 : s1.pc = offset base 1 := relocate base 0 4#64
  have addr1 : s1.getReg .x7 = SEL_BASE + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, symAnchorAddr.res, RegFile.get, E.eval, BinOp.eval, block, hbase]
    exact BitVec.add_comm _ _
  have addr1' : s1.getReg .x7 + signExtend12 2#12 = SEL_BASE + BitVec.ofNat 64 (i + 2) := by
    rw [addr1, BitVec.add_assoc]
    congr 1
    exact bv_ofNat_add i 2
  have fetch1 : fetch image s1 = some (.base (.LHU .x28 .x7 2#12)) := by
    rw [CodeAt.fetch_at code 1 _ (by rfl) s1 pc1]
    rfl
  have hi : i < 244 := by dsimp [i]; omega
  have st2 := Steps.of_lhu fetch1 (by
    rw [addr1']
    exact tableAccess (i + 2) 2 (by omega) (by omega) (by unfold SEL_LO; dsimp only [i]; omega))
  set s2 := (s1.setReg .x28 ((s1.getHalfword (s1.getReg .x7 + signExtend12 2#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run [.x7, .x28] image s s2 2 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 1 1
  have pos2 : s2.getReg .x28 = gammaAnchorPos (k / 88) := by
    change ((s1.setReg .x28 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1',
      tableHalfword (run1.table tab) _ (by omega) (by dsimp [i]; omega)]
    rfl
  exact ⟨s2, run2.steps, pc2, addr1, pos2, run2.regs, run2.mem⟩

private theorem anchorLoad {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {s : MachineState}
    (k : Nat) (hk : k < 5352) (pc2 : s.pc = offset base 2)
    (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 88)))
    (idx : s.getReg .x31 = BitVec.ofNat 64 (k % 88)) (tab : SelTableAt s) :
    ∃ t, Run Clob image s t 2 ∧
      t.pc = (if k % 88 = 0 then offset base 30 else offset base 4) ∧
      t.getReg .x28 = s.getReg .x28 ∧
      t.getReg .x7 = (gammaAnchor (k / 88)).rank ∧ t.getReg .x31 = BitVec.ofNat 64 (k % 88) := by
  let i := 4 * (k / 88)
  have hi : i < 244 := by dsimp [i]; omega
  have addr2 : s.getReg .x7 + signExtend12 0#12 = SEL_BASE + BitVec.ofNat 64 i := by
    change s.getReg .x7 + 0#64 = _
    rw [BitVec.add_zero, block]
  have fetch2 : fetch image s = some (.base (.LHU .x7 .x7 0#12)) := by
    rw [bodyFetch code 2 (by decide) _ (by rfl) s pc2]
    rfl
  have st3 := Steps.of_lhu fetch2 (by
    rw [addr2]
    exact tableAccess (i) 2 (by omega) (by omega) (by unfold SEL_LO; dsimp only [i]; omega))
  set s3 := (s.setReg .x7 ((s.getHalfword (s.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
  have run3 : Run Clob image s s3 1 := Run.setReg st3 (by decide)
  have pc3 : s3.pc = offset base 3 := by
    change s.pc + 4#64 = _
    rw [pc2]
    exact offset_add base 2 1
  have rank3 : s3.getReg .x7 = (gammaAnchor (k / 88)).rank := by
    change ((s.setReg .x7 _).setPC _).getReg .x7 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr2,
      tableHalfword tab _ (by omega) (by dsimp [i]; omega)]
    rfl
  have idx3 : s3.getReg .x31 = BitVec.ofNat 64 (k % 88) := idx
  have subF : CodeAt image (offset base 3) (frag 3 1) := bodySub code 3 1 (by decide) (by decide)
  have st4 := symRun_reloc symAnchorFinish rfl subF s3 pc3 trivial
  set s4 := symAnchorFinish.res.st.toState s3 (symAnchorFinish.res.pc.eval s3 + (offset base 3 - 0x1000#64))
  have run4' : Run [] image s3 s4 1 :=
    ⟨st4, symRegs (r := symAnchorFinish.res) rfl, SymState.memEq_of_nil (st := symAnchorFinish.res.st) rfl s3 _⟩
  refine ⟨s4, run3.trans (run4'.mono (by simp)), ?_,
    (run4'.regs .x28 (by decide)), (run4'.regs .x7 (by decide)).trans rank3,
    (run4'.regs .x31 (by decide)).trans idx3⟩
  simp only [s4, SymState.toState_pc, symAnchorFinish.res, E.eval, BinOp.eval, CmpOp.eval, idx3]
  by_cases hz : k % 88 = 0
  · simp only [hz, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    exact relocate base 3 108#64
  · simp only [hz, beq_eq_false_iff_ne.mpr (word_nonzero (n := k % 88) (by omega) hz), Bool.false_eq_true, ↓reduceIte]
    exact relocate base 3 4#64

/-- `[4..13)`: load the anchor's payload word and align the sentinel-terminated buffer. -/
private theorem initRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {s : MachineState}
    (b : Nat) (pc : s.pc = offset base 4) (pos : s.getReg .x28 = gammaAnchorPos b)
    (hok : gammaWordOk (gammaAnchorQ b) = true)
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Run [.x12, .x13, .x14, .x28, .x30] image s t 9 ∧ t.pc = offset base 13 ∧
      t.getReg .x28 = (gammaAnchor b).q + SEL_BASE ∧ t.getReg .x30 = (gammaAnchor b).w ∧
      t.getReg .x13 = 1#64 := by
  have subA : CodeAt image (offset base 4) (frag 4 4) := bodySub code 4 4 (by decide) (by decide)
  have st1 := symRun_reloc symInitA rfl subA s pc trivial
  set s1 := symInitA.res.st.toState s (symInitA.res.pc.eval s + (offset base 4 - 0x1000#64))
  have run1 : Run [.x12, .x14, .x28] image s s1 4 :=
    ⟨st1, symRegs (r := symInitA.res) rfl, SymState.memEq_of_nil (st := symInitA.res.st) rfl s _⟩
  have pc1 : s1.pc = offset base 8 := relocate base 4 16#64
  have q1 : s1.getReg .x28 = gammaAnchorQ b + SEL_BASE := by
    simp only [s1, SymState.toState_getReg, symInitA.res, RegFile.get, E.eval, BinOp.eval, pos, hbase]
    rfl
  have sh1 : s1.getReg .x14 = gammaAnchorPos b &&& 31#64 := by
    simp only [s1, SymState.toState_getReg, symInitA.res, RegFile.get, E.eval, BinOp.eval, pos]
  have fetch1 : fetch image s1 = some (.base (.LWU .x30 .x28 244#12)) := by
    rw [bodyFetch code 8 (by decide) _ (by rfl) s1 pc1]
    rfl
  have st2 := Steps.of_lwu fetch1 (by rw [q1]; exact wordAccess _ hok)
  set s2 := (s1.setReg .x30 ((s1.getWord32 (s1.getReg .x28 + signExtend12 244#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run [.x12, .x13, .x14, .x28, .x30] image s1 s2 1 := Run.setReg st2 (by decide)
  have pc2 : s2.pc = offset base 9 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 8 1
  have w2 : s2.getReg .x30 = gammaWordAt (gammaAnchorQ b) := by
    change ((s1.setReg .x30 _).setPC _).getReg .x30 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), q1, wordLoad (run1.table tab) _ hok]
  have q2 : s2.getReg .x28 = gammaAnchorQ b + SEL_BASE := by
    change ((s1.setReg .x30 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 .x28 _ (by decide), q1]
  have sh2 : s2.getReg .x14 = gammaAnchorPos b &&& 31#64 := by
    change ((s1.setReg .x30 _).setPC _).getReg .x14 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 .x14 _ (by decide), sh1]
  have subB : CodeAt image (offset base 9) (frag 9 4) := bodySub code 9 4 (by decide) (by decide)
  have st3 := symRun_reloc symInitB rfl subB s2 pc2 trivial
  set s3 := symInitB.res.st.toState s2 (symInitB.res.pc.eval s2 + (offset base 9 - 0x1000#64))
  have run3 : Run [.x12, .x13, .x30] image s2 s3 4 :=
    ⟨st3, symRegs (r := symInitB.res) rfl, SymState.memEq_of_nil (st := symInitB.res.st) rfl s2 _⟩
  refine ⟨s3, ((run1.mono (by intro r; cases r <;> decide)).trans run2).trans
      (run3.mono (by intro r; cases r <;> decide)), relocate base 9 16#64,
    (run3.regs .x28 (by decide)).trans q2, ?_, ?_⟩
  · simp only [s3, SymState.toState_getReg, symInitB.res, RegFile.get, E.eval, BinOp.eval, w2, sh2]
    rfl
  · simp only [s3, SymState.toState_getReg, symInitB.res, RegFile.get, E.eval, BinOp.eval]

/-- Code at the appended entry decodes one index, with no memory writes. -/
theorem selectRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = offset base 2) (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 88)))
    (pos : s.getReg .x28 = gammaAnchorPos (k / 88)) (idx : s.getReg .x31 = BitVec.ofNat 64 (k % 88))
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 + gammaMaxGapCycles ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨hok, out, walk, rankOut, costOut⟩ := gammaLookup_spec k hk
  obtain ⟨pivot, ranA, pcA, posA, rankA, countA⟩ := anchorLoad code k hk pc block idx tab
  have finish : ∀ (u : MachineState) (n : Nat), Run Clob image s u n → u.pc = offset base 30 →
      n + 1 ≤ 4 + gammaMaxGapCycles → (u.getReg .x7).toNat = d180Sel k →
      ∃ t n, Steps image s n n t ∧ n ≤ 4 + gammaMaxGapCycles ∧
        t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
        RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u n ranU pcu hn hr
    have hu : fetch image u = some (.base (.JALR .x0 .x5 0#12)) := by
      rw [bodyFetch code 30 (by decide) _ (by rfl) u pcu]
      rfl
    have stepRet : Steps image u 1 1 (u.setPC (u.getReg .x5 &&& ~~~1#64)) := by
      refine Steps.step hu ?_ (Steps.refl _)
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
    have total := ranU.trans (Run.setPC (clob := Clob) stepRet)
    refine ⟨_, _, total.steps, hn, ?_, ?_, total.regs, total.mem⟩
    · change u.getReg .x5 &&& ~~~1#64 = _
      rw [ranU.regs .x5 (by decide)]
    · simpa only [MachineState.getReg_setPC] using hr
  by_cases hz : k % 88 = 0
  · rw [hz] at walk
    rw [gammaWalk, Option.some.injEq] at walk
    subst out
    exact finish pivot 2 ranA (by simpa [hz] using pcA) (by omega) (by rw [rankA]; exact rankOut)
  · obtain ⟨u, ranI, pcI, qI, wI, oneI⟩ := initRun code (k / 88) (by simpa [hz] using pcA)
      (posA.trans pos) hok ((ranA.regs .x2 (by decide)).trans hbase) (ranA.table tab)
    obtain ⟨v, ranB, hcost, pcv, rankv⟩ := walkRun code (k % 88) (by omega) walk
      (by simpa [hz] using pcI) qI wI ((ranI.regs .x7 (by decide)).trans rankA) oneI
      ((ranI.regs .x31 (by decide)).trans countA)
      ((ranI.regs .x2 (by decide)).trans ((ranA.regs .x2 (by decide)).trans hbase)) (ranI.table (ranA.table tab))
    have h9 : (gammaAnchor (k / 88)).cost = 9 := rfl
    exact finish v _ ((ranA.trans (ranI.mono (by intro r; cases r <;> decide))).trans ranB) pcv
      (by omega) (by rw [rankv]; exact rankOut)


end ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
