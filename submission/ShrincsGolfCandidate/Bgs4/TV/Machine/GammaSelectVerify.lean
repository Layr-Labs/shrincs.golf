import ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyGamma
import ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.GammaSelectVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyGamma
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.TV.Machine.Images
open ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

set_option maxRecDepth 50000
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

def Clob : List Reg := [.x7, .x12, .x13, .x14, .x15, .x28, .x30, .x31]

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
    (h : Run clob image s t n) (ht : VerifySelTableAt s) : VerifySelTableAt t :=
  fun i hi => by
    unfold MachineState.getByte at *
    rw [h.mem]
    exact ht i hi

private theorem Run.setReg {clob : List Reg} {image : Image} {s : MachineState} {r : Reg} {v p : Word}
    (h : Steps image s 1 1 ((s.setReg r v).setPC p)) (hr : r ∈ clob) :
    Run clob image s ((s.setReg r v).setPC p) 1 :=
  ⟨h, (setReg_regsPreserved hr s v).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun _ => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

private theorem Run.setPC {clob : List Reg} {image : Image} {s : MachineState} {p : Word}
    (h : Steps image s 1 1 (s.setPC p)) : Run clob image s (s.setPC p) 1 :=
  ⟨h, setPC_regsPreserved clob _ _, fun _ => rfl⟩

private theorem tableAccess (i w : Nat) (hi : i < 1656) (hw : i + w ≤ 1656)
    (hal : (VERIFY_SEL_LO + i) % w = 0) : accessValid (VERIFY_SEL_BASE + BitVec.ofNat 64 i) w = true := by
  apply accessValid_of_nat
  · rw [verify_sel_addr_toNat i hi]
    unfold VERIFY_SEL_LO MEMORY_BYTES at *
    omega
  · rwa [verify_sel_addr_toNat i hi]

private theorem tableByte {s : MachineState} (h : VerifySelTableAt s) (i : Nat) (hi : i < 1656) :
    s.getByte (VERIFY_SEL_BASE + BitVec.ofNat 64 i) = VerifyGamma.tableByte i :=
  (h i hi).trans (prunedVerifyGammaByte_eq i hi).symm

private def frag (i n : Nat) : List (BitVec 32) := (gammaSelectVerifyCode.drop i).take n

/-- The two anchor-address instructions run in the caller's free slots. The
    appended body uses the original instruction indices starting at two. -/
private theorem bodySub {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (i len : Nat) (hi : 2 ≤ i) (hlen : i + len ≤ 54) :
    CodeAt image (offset base i) (frag i len) := by
  have hc : (gammaSelectVerifyCode.drop 2).length = 52 := rfl
  have hs := CodeAt.sub code (i - 2) len (by rw [hc]; omega)
  have he : 2 + (i - 2) = i := by omega
  rw [offset_add, List.drop_drop, he] at hs
  exact hs

private theorem bodyFetch {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (i : Nat) (hi : 2 ≤ i) (w : BitVec 32)
    (hw : (gammaSelectVerifyCode.drop 2)[i - 2]? = some w) (s : MachineState)
    (pc : s.pc = offset base i) : fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at code (i - 2) w hw s
  rw [offset_add, show 2 + (i - 2) = i by omega]
  exact pc

shrincs_block symAnchorAddr := symRun {} (frag 0 1) 0x1000#64 2
shrincs_block symAnchorFinish := symRun {} (frag 3 2) 0x1000#64 3

private theorem symRegs {clob : List Reg} {s : MachineState} {p : Word} {r : Result}
    (hr : regFilePreserved clob r.st.regs = true) :
    RegsPreserved clob s (r.st.toState s p) :=
  SymState.regsPreserved hr s p

private theorem shr5 (p : Word) : p >>> 5 = BitVec.ofNat 64 (p.toNat / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt
    (lt_of_le_of_lt (Nat.div_le_self _ _) p.isLt)]

private theorem word_nonzero {n : Nat} (hn : n < 256) (hpos : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  apply hpos
  have hn' := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at hn'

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

private theorem tableHalfword {s : MachineState} (tab : VerifySelTableAt s) (i : Nat)
    (hi : i + 2 ≤ 1656) (hal : i % 2 = 0) :
    s.getHalfword (VERIFY_SEL_BASE + BitVec.ofNat 64 i) = VerifyGamma.gammaHalfword i := by
  apply BitVec.eq_of_toNat_eq
  rw [getHalfword_toNat_bytes s _ (by rw [verify_sel_addr_toNat _ (by omega)]; unfold VERIFY_SEL_LO; omega)]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1]
  rw [tableByte tab i (by omega), tableByte tab (i + 1) (by omega)]
  rw [VerifyGamma.gammaHalfword, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (VerifyGamma.tableByte i).isLt,
    Nat.shiftLeft_eq]
  omega

private theorem word_mod256 (k : Nat) (hk : k < 5352) :
    BitVec.ofNat 64 k &&& 255#64 = BitVec.ofNat 64 (k % 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : k % 256 < 2 ^ 64)]
  change k &&& 255 = k % 256
  exact Nat.and_two_pow_sub_one_eq_mod k 8

/-- Loads the anchor's bit position and leaves the anchor address in x7. -/
theorem prepareAnchor {image : Image} {base : Word}
    (code : CodeAt image base (frag 0 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = base) (block : s.getReg .x7 = BitVec.ofNat 64 (4 * (k / 256)))
    (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = offset base 2 ∧
      t.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 256)) ∧
      t.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos ∧
      RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let i := 4 * (k / 256)
  have subA : CodeAt image (offset base 0) (frag 0 1) := CodeAt.sub code 0 1 (by decide)
  have st1 := symRun_reloc symAnchorAddr rfl subA s (by simpa [offset] using pc) trivial
  set s1 := symAnchorAddr.res.st.toState s (symAnchorAddr.res.pc.eval s + (offset base 0 - 0x1000#64))
  have run1' : Run [.x7] image s s1 1 :=
    ⟨st1, symRegs (r := symAnchorAddr.res) rfl, SymState.memEq_of_nil (st := symAnchorAddr.res.st) rfl s _⟩
  have run1 : Run [.x7, .x28] image s s1 1 := run1'.mono (by intro r; cases r <;> decide)
  have pc1 : s1.pc = offset base 1 := relocate base 0 4#64
  have addr1 : s1.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, symAnchorAddr.res, RegFile.get, E.eval, BinOp.eval, block, hbase]
    exact BitVec.add_comm _ _
  have addr1' : s1.getReg .x7 + signExtend12 2#12 = VERIFY_SEL_BASE + BitVec.ofNat 64 (i + 2) := by
    rw [addr1, BitVec.add_assoc]
    congr 1
    exact bv_ofNat_add i 2
  have fetch1 : fetch image s1 = some (.base (.LHU .x28 .x7 2#12)) := by
    rw [CodeAt.fetch_at code 1 _ (by rfl) s1 pc1]
    rfl
  have hi : i < 84 := by dsimp [i]; omega
  have st2 := Steps.of_lhu fetch1 (by
    rw [addr1']
    exact tableAccess (i + 2) 2 (by omega) (by omega) (by unfold VERIFY_SEL_LO; dsimp only [i]; omega))
  set s2 := (s1.setReg .x28 ((s1.getHalfword (s1.getReg .x7 + signExtend12 2#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run [.x7, .x28] image s s2 2 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 1 1
  have pos2 : s2.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos := by
    change ((s1.setReg .x28 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1',
      tableHalfword (run1.table tab) _ (by omega) (by dsimp [i]; omega)]
    rfl
  exact ⟨s2, run2.steps, pc2, addr1, pos2, run2.regs, run2.mem⟩

private theorem anchorRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) {s : MachineState}
    (k : Nat) (hk : k < 5352) (pc2 : s.pc = offset base 2)
    (block : s.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 256)))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (pos : s.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos) (tab : VerifySelTableAt s) :
    ∃ t, Run Clob image s t 3 ∧
      t.pc = (if k % 256 = 0 then offset base 23 else offset base 5) ∧
      t.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos ∧
      t.getReg .x7 = (VerifyGamma.gammaAnchor (k / 256)).rank ∧ t.getReg .x31 = BitVec.ofNat 64 (k % 256) := by
  let i := 4 * (k / 256)
  have hi : i < 84 := by dsimp [i]; omega
  have addr2 : s.getReg .x7 + signExtend12 0#12 = VERIFY_SEL_BASE + BitVec.ofNat 64 i := by
    change s.getReg .x7 + 0#64 = _
    rw [BitVec.add_zero, block]
  have fetch2 : fetch image s = some (.base (.LHU .x7 .x7 0#12)) := by
    rw [bodyFetch code 2 (by decide) _ (by rfl) s pc2]
    rfl
  have st3 := Steps.of_lhu fetch2 (by
    rw [addr2]
    exact tableAccess (i) 2 (by omega) (by omega) (by unfold VERIFY_SEL_LO; dsimp only [i]; omega))
  set s3 := (s.setReg .x7 ((s.getHalfword (s.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
  have run3 : Run Clob image s s3 1 := Run.setReg st3 (by decide)
  have pc3 : s3.pc = offset base 3 := by
    change s.pc + 4#64 = _
    rw [pc2]
    exact offset_add base 2 1
  have rank3 : s3.getReg .x7 = (VerifyGamma.gammaAnchor (k / 256)).rank := by
    change ((s.setReg .x7 _).setPC _).getReg .x7 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr2,
      tableHalfword tab _ (by omega) (by dsimp [i]; omega)]
    rfl
  have pos3 : s3.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos := pos
  have idx3 : s3.getReg .x31 = BitVec.ofNat 64 k := idx
  have subF : CodeAt image (offset base 3) (frag 3 2) := bodySub code 3 2 (by decide) (by decide)
  have st4 := symRun_reloc symAnchorFinish rfl subF s3 pc3 trivial
  set s4 := symAnchorFinish.res.st.toState s3 (symAnchorFinish.res.pc.eval s3 + (offset base 3 - 0x1000#64))
  have run4' : Run [.x31] image s3 s4 2 :=
    ⟨st4, symRegs (r := symAnchorFinish.res) rfl, SymState.memEq_of_nil (st := symAnchorFinish.res.st) rfl s3 _⟩
  refine ⟨s4, run3.trans (run4'.mono (by intro r; cases r <;> decide)), ?_,
    (run4'.regs .x28 (by decide)).trans pos3, (run4'.regs .x7 (by decide)).trans rank3, ?_⟩
  · simp only [s4, SymState.toState_pc, symAnchorFinish.res, E.eval, BinOp.eval, CmpOp.eval, idx3, word_mod256 k hk]
    by_cases hz : k % 256 = 0
    · simp only [hz, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact relocate base 3 80#64
    · simp only [hz, beq_eq_false_iff_ne.mpr (word_nonzero (n := k % 256) (by omega) hz), Bool.false_eq_true, ↓reduceIte]
      exact relocate base 3 8#64
  · simp only [s4, SymState.toState_getReg, symAnchorFinish.res, RegFile.get, E.eval, BinOp.eval, idx3, word_mod256 k hk]

private theorem getWord32_bytes (s : MachineState) (a : Word) (al : a.toNat % 4 = 0) :
    s.getWord32 a = s.getByte (a + 3#64) ++ s.getByte (a + 2#64) ++ s.getByte (a + 1#64) ++ s.getByte a := by
  have ha := a.isLt
  have atNat (j : Nat) (hj : j < 4) : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hal (j : Nat) (hj : j < 4) : alignToDword (a + BitVec.ofNat 64 j) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, atNat j hj]
    omega
  have hob (j : Nat) (hj : j < 4) : byteOffset (a + BitVec.ofNat 64 j) = a.toNat % 8 + j := by
    rw [byteOffset_eq, atNat j hj]
    omega
  apply BitVec.eq_of_toNat_eq
  unfold MachineState.getWord32 MachineState.getByte
  rw [hal 1 (by decide), hal 2 (by decide), hal 3 (by decide),
    hob 1 (by decide), hob 2 (by decide), hob 3 (by decide), byteOffset_eq]
  generalize s.getMem (alignToDword a) = w
  simp only [extractWord32, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_append, Nat.shiftLeft_eq]
  have alignMul : a.toNat % 8 / 4 * 32 = a.toNat % 8 * 8 := by omega
  rw [alignMul, show (a.toNat % 8 + 1) * 8 = a.toNat % 8 * 8 + 8 by ring,
    show (a.toNat % 8 + 2) * 8 = a.toNat % 8 * 8 + 16 by ring,
    show (a.toNat % 8 + 3) * 8 = a.toNat % 8 * 8 + 24 by ring]
  simp only [pow_add, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (a.toNat % 8 * 8) = x
  have hor (p q : Nat) (hq : q < 2 ^ 8) : p * 2 ^ 8 ||| q = p * 2 ^ 8 + q := by
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hq, Nat.shiftLeft_eq]
  repeat rw [hor _ _ (Nat.mod_lt _ (by decide))]
  omega

private theorem wordCountBits (j : Nat) (hj : j < 64) : (BitVec.ofNat 64 j).toNat % 64 = j := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hj]

private theorem wordDec (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem signedBias (n : Nat) (h : n < 64) :
    BitVec.slt (BitVec.ofNat 64 n - 19#64) 0#64 = decide (n < 19) := by
  interval_cases n <;> decide

private theorem countBias_add (n : Nat) : (BitVec.ofNat 64 n - 19#64) + 32#64 = BitVec.ofNat 64 (n + 32) - 19#64 := by
  rw [← bv_ofNat_add]
  abel

private theorem negOne : -(1#64 : Word) = 18446744073709551615#64 := by decide

private theorem countBias_sub (n j : Nat) (hj : j ≤ n) :
    (BitVec.ofNat 64 n - 19#64) - BitVec.ofNat 64 j = BitVec.ofNat 64 (n - j) - 19#64 := by
  have hn : n = n - j + j := by omega
  conv_lhs => rw [hn, ← bv_ofNat_add]
  abel

private def traceState (base : Word) (i : Nat) (s : MachineState) (r : Result) : MachineState :=
  r.st.toState s (r.pc.eval s + (offset base i - 0x1000#64))

private theorem traceRun {image : Image} {base : Word} {i n : Nat} {s : MachineState} {r : Result}
    {clob : List Reg} (step : Steps image s n n (traceState base i s r))
    (regs : regFilePreserved clob r.st.regs = true) (mem : r.st.mem = []) :
    Run clob image s (traceState base i s r) n :=
  ⟨step, symRegs (r := r) regs, SymState.memEq_of_nil mem s _⟩

private structure BufferAt (s : MachineState) (b : VerifyGamma.Buffer) : Prop where
  ptr : s.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * b.index)
  bits : s.getReg .x12 = b.bits
  count : s.getReg .x13 = BitVec.ofNat 64 b.count - 19#64
  length : b.count ≤ 50
  idx : b.index < 393
  ctz : s.getReg .x15 = VerifyGamma.zeroCountTable

private theorem tableWord {s : MachineState} (tab : VerifySelTableAt s) (i : Nat) (hi : i < 393) :
    (s.getWord32 (VERIFY_SEL_BASE + BitVec.ofNat 64 (84 + 4 * i))).zeroExtend 64 = VerifyGamma.streamWord i := by
  let a := VERIFY_SEL_BASE + BitVec.ofNat 64 (84 + 4 * i)
  have al : a.toNat % 4 = 0 := by
    rw [show a = _ from rfl, verify_sel_addr_toNat _ (by omega), VERIFY_SEL_LO]
    omega
  have addr (j : Nat) : a + BitVec.ofNat 64 j = VERIFY_SEL_BASE + BitVec.ofNat 64 (84 + 4 * i + j) := by
    rw [show a = _ from rfl, BitVec.add_assoc, bv_ofNat_add]
  change (s.getWord32 a).zeroExtend 64 = _
  rw [getWord32_bytes s a al, addr 3, addr 2, addr 1]
  simp only [tableByte tab _ (by omega : 84 + 4 * i + 3 < 1656),
    tableByte tab _ (by omega : 84 + 4 * i + 2 < 1656), tableByte tab _ (by omega : 84 + 4 * i + 1 < 1656)]
  rw [tableByte tab (84 + 4 * i) (by omega)]
  rfl

private theorem loadStreamWord {image : Image} {base : Word} {rd : Reg}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (i j : Nat) (hj : j < 393) (hi : 2 ≤ i) (w : BitVec 32)
    (hw : (gammaSelectVerifyCode.drop 2)[i - 2]? = some w)
    (hdec : decodeInstruction w = some (.base (.LWU rd .x14 84#12))) (hrd : rd ≠ .x0)
    (s : MachineState) (pc : s.pc = offset base i)
    (ptr : s.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * j)) (tab : VerifySelTableAt s) :
    ∃ t, Run [rd] image s t 1 ∧ t.pc = offset base (i + 1) ∧ t.getReg rd = VerifyGamma.streamWord j := by
  have addr : s.getReg .x14 + signExtend12 84#12 = VERIFY_SEL_BASE + BitVec.ofNat 64 (84 + 4 * j) := by
    rw [ptr, BitVec.add_assoc, show signExtend12 84#12 = BitVec.ofNat 64 84 from rfl, bv_ofNat_add, Nat.add_comm (4 * j)]
  have hf : fetch image s = some (.base (.LWU rd .x14 84#12)) :=
    (bodyFetch code i hi _ hw s pc).trans hdec
  have st := Steps.of_lwu hf (by rw [addr]; exact tableAccess _ 4 (by omega) (by omega) (by unfold VERIFY_SEL_LO; omega))
  let t := (s.setReg rd ((s.getWord32 (s.getReg .x14 + signExtend12 84#12)).zeroExtend 64)).setPC (s.pc + 4#64)
  refine ⟨t, Run.setReg st (by simp), ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [pc]; exact offset_add base i 1
  · change ((s.setReg rd _).setPC _).getReg rd = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, addr, tableWord tab _ hj]

shrincs_block symInitPre := symRun {} (frag 5 3) 0x1000#64 4
shrincs_block symInitPost := symRun {} (frag 9 6) 0x1000#64 7

private theorem wordMod32 (p : Word) : p &&& 31#64 = BitVec.ofNat 64 (p.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (31#64 : Word).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]

private def InitClob : List Reg := [.x12, .x13, .x14, .x15, .x28]

private theorem bufferInit {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (s : MachineState) (p : Word) (hp : p.toNat / 32 < 393) (pc : s.pc = offset base 5)
    (p28 : s.getReg .x28 = p) (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t, Run InitClob image s t 10 ∧ t.pc = offset base 15 ∧ BufferAt t (VerifyGamma.startBuffer p) := by
  have pre := traceRun (clob := [.x14])
    (symRun_reloc symInitPre rfl (bodySub code 5 3 (by decide) (by decide)) s pc trivial) rfl rfl
  let u := traceState base 5 s symInitPre.res
  have upc : u.pc = offset base 8 := relocate base 5 12#64
  have uptr : u.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (p.toNat / 32)) := by
    simp only [u, traceState, SymState.toState_getReg, symInitPre.res, RegFile.get, E.eval, BinOp.eval,
      p28, hbase, show (5#64 : Word).toNat % 64 = 5 from rfl,
      show (2#64 : Word).toNat % 64 = 2 from rfl, shr5, bv_ofNat_shl]
    rw [Nat.mul_comm, BitVec.add_comm]; rfl
  obtain ⟨v, ld, vpc, vword⟩ := loadStreamWord (rd := .x12) code 8 (p.toNat / 32) hp (by decide) _ rfl rfl (by decide) u upc uptr (pre.table tab)
  have post := traceRun (clob := [.x12, .x13, .x15, .x28])
    (symRun_reloc symInitPost rfl (bodySub code 9 6 (by decide) (by decide)) v vpc trivial) rfl rfl
  let t := traceState base 9 v symInitPost.res
  have off : v.getReg .x28 = p := (ld.regs .x28 (by decide)).trans ((pre.regs .x28 (by decide)).trans p28)
  refine ⟨t, ((pre.mono (clob' := InitClob) (by decide)).trans (ld.mono (by decide))).trans (post.mono (by decide)),
    relocate base 9 24#64, ?_⟩
  refine ⟨(post.regs .x14 (by decide)).trans ((ld.regs .x14 (by decide)).trans uptr), ?_, ?_, by change 32 - p.toNat % 32 ≤ 50; omega, hp, ?_⟩
  · simp only [t, traceState, SymState.toState_getReg, symInitPost.res, RegFile.get, E.eval, BinOp.eval,
      off, vword, VerifyGamma.startBuffer, wordMod32]
    rw [wordCountBits (p.toNat % 32) (by omega)]
  · simp only [t, traceState, SymState.toState_getReg, symInitPost.res, RegFile.get, E.eval, BinOp.eval,
      off, VerifyGamma.startBuffer, wordMod32]
    rw [← countBias_sub 32 (p.toNat % 32) (by omega)]
    rfl
  · rfl

shrincs_block symRefillChoice := symRun {} (frag 15 1) 0x1000#64 2
shrincs_block symRefillPtr := symRun {} (frag 47 1) 0x1000#64 2
shrincs_block symRefillTail := symRun {} (frag 49 5) 0x1000#64 6

private def RefillClob : List Reg := [.x12, .x13, .x14, .x28, .x30]

private theorem refillRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (s : MachineState) (pc : s.pc = offset base 15) (tab : VerifySelTableAt s)
    {b u : VerifyGamma.Buffer} {k : Nat} (buf : BufferAt s b)
    (hr : VerifyGamma.refill b = some (u, k)) :
    ∃ t, Run RefillClob image s t k ∧ t.pc = offset base 16 ∧ BufferAt t u := by
  have choice := traceRun (clob := [])
    (symRun_reloc symRefillChoice rfl (bodySub code 15 1 (by decide) (by decide)) s pc trivial) rfl rfl
  let a := traceState base 15 s symRefillChoice.res
  have abuf : BufferAt a b := by
    refine ⟨?_, ?_, ?_, buf.length, buf.idx, ?_⟩
    · exact (choice.regs .x14 (by decide)).trans buf.ptr
    · exact (choice.regs .x12 (by decide)).trans buf.bits
    · exact (choice.regs .x13 (by decide)).trans buf.count
    · exact (choice.regs .x15 (by decide)).trans buf.ctz
  have neg := signedBias b.count (by have := buf.length; omega)
  unfold VerifyGamma.refill at hr
  by_cases many : b.count < 19
  · rw [if_pos many] at hr
    by_cases valid : b.index + 1 < 393
    · rw [if_pos valid] at hr
      cases hr
      have apc : a.pc = offset base 47 := by
        simp only [a, traceState, SymState.toState_pc, symRefillChoice.res, E.eval, CmpOp.eval,
          buf.count, neg, many, decide_true, ↓reduceIte]
        exact relocate base 15 128#64
      have advance := traceRun (clob := [.x14])
        (symRun_reloc symRefillPtr rfl (bodySub code 47 1 (by decide) (by decide)) a apc trivial) rfl rfl
      let a' := traceState base 47 a symRefillPtr.res
      have apc' : a'.pc = offset base 48 := relocate base 47 4#64
      have aptr' : a'.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (b.index + 1)) := by
        simp only [a', traceState, SymState.toState_getReg, symRefillPtr.res, RegFile.get, E.eval, BinOp.eval, abuf.ptr]
        rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
        congr 2
      have before := (choice.mono (clob' := RefillClob) (by decide)).trans (advance.mono (by decide))
      obtain ⟨v, ld, vpc, vword⟩ := loadStreamWord (rd := .x28) code 48 (b.index + 1) valid (by decide) _ rfl rfl (by decide) a' apc' aptr' (before.table tab)
      have tail := traceRun (clob := [.x12, .x13, .x28, .x30])
        (symRun_reloc symRefillTail rfl (bodySub code 49 5 (by decide) (by decide)) v vpc trivial) rfl rfl
      let t := traceState base 49 v symRefillTail.res
      have h12 := (ld.regs .x12 (by decide)).trans ((advance.regs .x12 (by decide)).trans abuf.bits)
      have h13 := (ld.regs .x13 (by decide)).trans ((advance.regs .x13 (by decide)).trans abuf.count)
      have cntOff : (BitVec.ofNat 64 b.count - 19#64) + 19#64 = BitVec.ofNat 64 b.count := by abel
      have regCt : (t.getReg .x13) = BitVec.ofNat 64 (b.count + 32) - 19#64 := by
        simp only [t, traceState, SymState.toState_getReg, symRefillTail.res, RegFile.get, E.eval, BinOp.eval, h13, countBias_add]
      have hpcT : t.pc = offset base 16 := by
        simp only [t, traceState, SymState.toState_pc, symRefillTail.res, E.eval, BinOp.eval]
        exact relocate base 49 (-132#64)
      have run := (before.trans (ld.mono (by decide))).trans (tail.mono (by decide))
      refine ⟨t, run, hpcT, ⟨(tail.regs .x14 (by decide)).trans ((ld.regs .x14 (by decide)).trans aptr'), ?_,
        regCt, by change b.count + 32 ≤ 50; omega, valid,
        (tail.regs .x15 (by decide)).trans ((ld.regs .x15 (by decide)).trans ((advance.regs .x15 (by decide)).trans abuf.ctz))⟩⟩
      simp only [t, traceState, SymState.toState_getReg, symRefillTail.res, RegFile.get, E.eval, BinOp.eval,
        h12, h13, cntOff, vword]
      rw [wordCountBits b.count (by omega)]
    · simp [valid] at hr
  · rw [if_neg many] at hr
    cases hr
    have apc : a.pc = offset base 16 := by
      simp only [a, traceState, SymState.toState_pc, symRefillChoice.res, E.eval, CmpOp.eval,
        buf.count, neg, many, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 15 4#64
    exact ⟨a, choice.mono (by decide), apc, abuf⟩

shrincs_block symNibble := symRun {} (frag 25 2) 0x1000#64 3
shrincs_block symSkipNibble := symRun {} (frag 27 3) 0x1000#64 4
shrincs_block symSmallNibble := symRun {} (frag 30 6) 0x1000#64 7

private theorem word_nonzero64 {n : Nat} (hn : n < 2 ^ 64) (hpos : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  apply hpos
  have h' := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt hn] at h'

private theorem nibbleRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) :
    ∀ (fuel z : Nat) (bits : Word) (p : VerifyGamma.Prefix) (s : MachineState),
      z + 4 * fuel ≤ 12 → VerifyGamma.scanNibbles fuel z bits = some p → s.pc = offset base 25 →
      s.getReg .x12 = bits → s.getReg .x30 = BitVec.ofNat 64 z →
      s.getReg .x15 = VerifyGamma.zeroCountTable →
      ∃ t, Run [.x12, .x28, .x30] image s t (p.cost + 6) ∧ t.pc = offset base 36 ∧
        t.getReg .x12 = p.bits ∧ t.getReg .x30 = BitVec.ofNat 64 p.zeros := by
  intro fuel
  induction fuel with
  | zero => intro z bits p s hz h; simp [VerifyGamma.scanNibbles] at h
  | succ fuel ih =>
    intro z bits p s hz h pc s12 s30 s15
    let nib := (bits &&& 15#64).toNat
    have hbNib : nib < 16 := by
      change bits.toNat &&& (2 ^ 4 - 1) < 16
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    have nibWord : bits &&& 15#64 = BitVec.ofNat 64 nib := by simp [nib]
    have read := traceRun (clob := [.x28])
      (symRun_reloc symNibble rfl (bodySub code 25 2 (by decide) (by decide)) s pc trivial) rfl rfl
    let u := traceState base 25 s symNibble.res
    have u28 : u.getReg .x28 = BitVec.ofNat 64 nib := by
      simp only [u, traceState, SymState.toState_getReg, symNibble.res, RegFile.get, E.eval, BinOp.eval, s12, nibWord]
    have u12 : u.getReg .x12 = bits := (read.regs .x12 (by decide)).trans s12
    have u30 : u.getReg .x30 = BitVec.ofNat 64 z := (read.regs .x30 (by decide)).trans s30
    have u15 : u.getReg .x15 = VerifyGamma.zeroCountTable := (read.regs .x15 (by decide)).trans s15
    unfold VerifyGamma.scanNibbles at h
    change (if nib = 0 then _ else _) = some p at h
    by_cases hn : nib = 0
    · rw [if_pos hn] at h
      cases eq : VerifyGamma.scanNibbles fuel (z + 4) (bits >>> 4) with
      | none => simp [eq] at h
      | some mid =>
        rw [eq] at h
        cases h
        have upc : u.pc = offset base 27 := by
          simp only [u, traceState, SymState.toState_pc, symNibble.res, E.eval, CmpOp.eval, BinOp.eval,
            s12, nibWord, hn, show BitVec.ofNat 64 0 = 0#64 from rfl,
            beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact relocate base 25 8#64
        have skip := traceRun (clob := [.x12, .x30])
          (symRun_reloc symSkipNibble rfl (bodySub code 27 3 (by decide) (by decide)) u upc trivial) rfl rfl
        let v := traceState base 27 u symSkipNibble.res
        have vpc : v.pc = offset base 25 := relocate base 27 (-8#64)
        have v12 : v.getReg .x12 = bits >>> 4 := by
          simp only [v, traceState, SymState.toState_getReg, symSkipNibble.res, RegFile.get, E.eval, BinOp.eval,
            u12, show (4#64 : Word).toNat % 64 = 4 from rfl]
        have v30 : v.getReg .x30 = BitVec.ofNat 64 (z + 4) := by
          simp only [v, traceState, SymState.toState_getReg, symSkipNibble.res, RegFile.get, E.eval, BinOp.eval, u30]
          exact bv_ofNat_add z 4
        obtain ⟨t, finish, tpc, t12, t30⟩ := ih (z + 4) (bits >>> 4) _ v (by omega) eq vpc v12 v30
          ((skip.regs .x15 (by decide)).trans u15)
        have pre := (read.mono (clob' := [.x12, .x28, .x30]) (by decide)).trans (skip.mono (by decide))
        exact ⟨t, (pre.trans finish).of_eq (by change 2 + 3 + (mid.cost + 6) = 5 + mid.cost + 6; omega), tpc, t12, t30⟩
    · rw [if_neg hn] at h
      cases h
      have upc : u.pc = offset base 30 := by
        simp only [u, traceState, SymState.toState_pc, symNibble.res, E.eval, CmpOp.eval, BinOp.eval,
          s12, nibWord, bne_iff_ne.mpr (word_nonzero64 (by omega) hn), ↓reduceIte]
        exact relocate base 25 20#64
      have decode := traceRun (clob := [.x12, .x28, .x30])
        (symRun_reloc symSmallNibble rfl (bodySub code 30 6 (by decide) (by decide)) u upc trivial) rfl rfl
      let t := traceState base 30 u symSmallNibble.res
      let low := ((VerifyGamma.zeroCountTable >>> (2 * nib)) &&& 3#64).toNat
      have hl : low < 4 := by
        dsimp only [low]
        rw [BitVec.toNat_and, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hlword : (VerifyGamma.zeroCountTable >>> (2 * nib)) &&& 3#64 = BitVec.ofNat 64 low := by
        apply BitVec.eq_of_toNat_eq
        rw [bv_ofNat_toNat_of_lt (by omega)]
      have hnshift : ((BitVec.ofNat 64 nib) <<< 1).toNat % 64 = 2 * nib := by
        rw [bv_ofNat_shl, show nib * 2 ^ 1 = 2 * nib by omega]; exact wordCountBits _ (by omega)
      have ht12 : t.getReg .x12 = bits >>> (low + 1) := by
        simp only [t, traceState, SymState.toState_getReg, symSmallNibble.res, RegFile.get, E.eval, BinOp.eval,
          u12, u15, u28, show (1#64 : Word).toNat % 64 = 1 from rfl, hnshift, hlword]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, wordCountBits _ (by omega)]
      have ht30 : t.getReg .x30 = BitVec.ofNat 64 (z + low) := by
        simp only [t, traceState, SymState.toState_getReg, symSmallNibble.res, RegFile.get, E.eval, BinOp.eval,
          u30, u15, u28, show (1#64 : Word).toNat % 64 = 1 from rfl, hnshift, hlword, bv_ofNat_add]
      exact ⟨t, (read.mono (by decide)).trans decode, relocate base 30 24#64, ht12, ht30⟩

shrincs_block symGapBranch := symRun {} (frag 16 2) 0x1000#64 3
shrincs_block symUnitGap := symRun {} (frag 18 3) 0x1000#64 4
shrincs_block symNonunitStart := symRun {} (frag 24 1) 0x1000#64 2
shrincs_block symNonunitEnd := symRun {} (frag 36 11) 0x1000#64 12
shrincs_block symNextGap := symRun {} (frag 21 2) 0x1000#64 3

private theorem maskedBit (b : Word) (h : ¬ b &&& 1#64 = 1#64) : b &&& 1#64 = 0#64 := by
  have range : (b &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  by_contra ht
  change (b &&& 1#64).toNat ≠ 0 at ht
  exact h (BitVec.eq_of_toNat_eq (by change (b &&& 1#64).toNat = 1; omega))

private theorem advanceBufferLength {b u : VerifyGamma.Buffer} {k : Nat} (h : VerifyGamma.refill b = some (u, k)) : 19 ≤ u.count := by
  unfold VerifyGamma.refill at h
  split at h
  · split at h
    · cases h; change 19 ≤ b.count + 32; omega
    · contradiction
  · cases h; omega

private theorem nextGap {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (s : MachineState) (pc : s.pc = offset base 21)
    (n : Nat) (hn : n < 256) (cnt : s.getReg .x31 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Run [.x31] image s t 2 ∧
      t.pc = offset base (if n = 0 then 23 else 15) ∧ t.getReg .x31 = BitVec.ofNat 64 n := by
  have run := traceRun (clob := [.x31])
    (symRun_reloc symNextGap rfl (bodySub code 21 2 (by decide) (by decide)) s pc trivial) rfl rfl
  let t := traceState base 21 s symNextGap.res
  refine ⟨t, run, ?_, ?_⟩
  · simp only [t, traceState, SymState.toState_pc, symNextGap.res, E.eval, BinOp.eval, CmpOp.eval, cnt, wordDec]
    by_cases hz : n = 0
    · subst n; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 21 8#64
    · simp only [hz, bne_iff_ne.mpr (word_nonzero64 (by omega) hz), ↓reduceIte]
      exact relocate base 21 (-24#64)
  · simp only [t, traceState, SymState.toState_getReg, symNextGap.res, RegFile.get, E.eval, BinOp.eval, cnt, wordDec]

private theorem bufferPreserved {clob : List Reg} {image : Image} {s t : MachineState} {k : Nat}
    (run : Run clob image s t k) {b : VerifyGamma.Buffer} (buf : BufferAt s b)
    (h12 : .x12 ∉ clob) (h13 : .x13 ∉ clob) (h14 : .x14 ∉ clob) (h15 : .x15 ∉ clob) : BufferAt t b :=
  ⟨(run.regs .x14 h14).trans buf.ptr, (run.regs .x12 h12).trans buf.bits, (run.regs .x13 h13).trans buf.count,
    buf.length, buf.idx, (run.regs .x15 h15).trans buf.ctz⟩

private theorem gapRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (n : Nat) (hn : n < 256) (s : MachineState) (c out : VerifyGamma.Cursor)
    (h : VerifyGamma.gammaAdvance c = some out) (pc : s.pc = offset base 15)
    (buf : BufferAt s c.buffer) (rank : s.getReg .x7 = c.rank)
    (rem : s.getReg .x31 = BitVec.ofNat 64 (n + 1)) (tab : VerifySelTableAt s) :
    ∃ t k, Run Clob image s t k ∧ out.cost = c.cost + k ∧
      t.pc = offset base (if n = 0 then 23 else 15) ∧
      BufferAt t out.buffer ∧ t.getReg .x7 = out.rank ∧ t.getReg .x31 = BitVec.ofNat 64 n := by
  cases hr : VerifyGamma.refill c.buffer with
  | none => simp [VerifyGamma.gammaAdvance, hr] at h
  | some rb =>
    obtain ⟨b, extra⟩ := rb
    have hbmin := advanceBufferLength hr
    obtain ⟨u, hU, upc, ubuf⟩ := refillRun code s pc tab buf hr
    have hbmax := ubuf.length
    have hBranch := traceRun (clob := [.x28])
      (symRun_reloc symGapBranch rfl (bodySub code 16 2 (by decide) (by decide)) u upc trivial) rfl rfl
    let v := traceState base 16 u symGapBranch.res
    have vbuf : BufferAt v b := bufferPreserved hBranch ubuf (by decide) (by decide) (by decide) (by decide)
    have vrank : v.getReg .x7 = c.rank := (hBranch.regs .x7 (by decide)).trans ((hU.regs .x7 (by decide)).trans rank)
    have vrem : v.getReg .x31 = BitVec.ofNat 64 (n + 1) :=
      (hBranch.regs .x31 (by decide)).trans ((hU.regs .x31 (by decide)).trans rem)
    have hPre := (hU.mono (clob' := Clob) (by decide)).trans (hBranch.mono (by decide))
    unfold VerifyGamma.gammaAdvance at h
    rw [hr] at h
    change (if b.bits &&& 1#64 = 1#64 then _ else _) = some out at h
    by_cases hbit : b.bits &&& 1#64 = 1#64
    · rw [if_pos hbit] at h
      change some _ = some out at h
      cases h
      have vpc : v.pc = offset base 18 := by
        simp only [v, traceState, SymState.toState_pc, symGapBranch.res, E.eval, CmpOp.eval, BinOp.eval, ubuf.bits,
          hbit, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact relocate base 16 8#64
      have hUnit := traceRun (clob := [.x7, .x12, .x13])
        (symRun_reloc symUnitGap rfl (bodySub code 18 3 (by decide) (by decide)) v vpc trivial) rfl rfl
      let w := traceState base 18 v symUnitGap.res
      have wpc : w.pc = offset base 21 := relocate base 18 12#64
      have wbuf : BufferAt w { b with bits := b.bits >>> 1, count := b.count - 1 } := by
        refine ⟨(hUnit.regs .x14 (by decide)).trans vbuf.ptr, ?_, ?_, by change b.count - 1 ≤ 50; omega,
          vbuf.idx, (hUnit.regs .x15 (by decide)).trans vbuf.ctz⟩
        · simp only [w, traceState, SymState.toState_getReg, symUnitGap.res, RegFile.get, E.eval, BinOp.eval, vbuf.bits, show (1#64 : Word).toNat % 64 = 1 from rfl]
        · simp only [w, traceState, SymState.toState_getReg, symUnitGap.res, RegFile.get, E.eval, BinOp.eval, vbuf.count]
          change (BitVec.ofNat 64 b.count - 19#64) + 18446744073709551615#64 = BitVec.ofNat 64 (b.count - 1) - 19#64
          rw [← negOne, ← BitVec.sub_eq_add_neg]
          exact countBias_sub b.count 1 (by omega)
      obtain ⟨t, hEnd, tpc, t31⟩ := nextGap code w wpc n hn ((hUnit.regs .x31 (by decide)).trans vrem)
      refine ⟨t, extra + 7, ((hPre.trans (hUnit.mono (by decide))).trans (hEnd.mono (by decide))).of_eq ?_, by change c.cost + extra + 7 = c.cost + (extra + 7); omega,
        tpc, bufferPreserved hEnd wbuf (by decide) (by decide) (by decide) (by decide), ?_, t31⟩
      · change extra + 2 + 3 + 2 = extra + 7; omega
      · rw [hEnd.regs .x7 (by decide)]
        simp only [w, traceState, SymState.toState_getReg, symUnitGap.res, RegFile.get, E.eval, BinOp.eval, vrank]
    · rw [if_neg hbit] at h
      cases hp : VerifyGamma.scanNibbles 3 0 b.bits with
      | none => simp [hp] at h
      | some pref =>
        rw [hp] at h
        change (if 2 * pref.zeros + 1 ≤ b.count then _ else _) = some out at h
        by_cases hcount : 2 * pref.zeros + 1 ≤ b.count
        · rw [if_pos hcount] at h
          change some _ = some out at h
          cases h
          have vpc : v.pc = offset base 24 := by
            simp only [v, traceState, SymState.toState_pc, symGapBranch.res, E.eval, CmpOp.eval, BinOp.eval, ubuf.bits,
              maskedBit _ hbit, beq_self_eq_true, ↓reduceIte]
            exact relocate base 16 32#64
          have hSet := traceRun (clob := [.x30])
            (symRun_reloc symNonunitStart rfl (bodySub code 24 1 (by decide) (by decide)) v vpc trivial) rfl rfl
          let w := traceState base 24 v symNonunitStart.res
          have wpc : w.pc = offset base 25 := relocate base 24 4#64
          have w12 : w.getReg .x12 = b.bits := (hSet.regs .x12 (by decide)).trans vbuf.bits
          have w15 : w.getReg .x15 = VerifyGamma.zeroCountTable := (hSet.regs .x15 (by decide)).trans vbuf.ctz
          have w30 : w.getReg .x30 = BitVec.ofNat 64 0 := by
            simp only [w, traceState, SymState.toState_getReg, symNonunitStart.res, RegFile.get, E.eval, BinOp.eval]
          obtain ⟨q, hNibble, qpc, q12, q30⟩ := nibbleRun code 3 0 b.bits pref w (by decide) hp wpc w12 w30 w15
          have hPayload := traceRun (clob := [.x7, .x12, .x13, .x28, .x30])
            (symRun_reloc symNonunitEnd rfl (bodySub code 36 11 (by decide) (by decide)) q qpc trivial) rfl rfl
          let y := traceState base 36 q symNonunitEnd.res
          have ypc : y.pc = offset base 21 := relocate base 36 (-60#64)
          have hMid := (hSet.mono (clob' := [.x12, .x28, .x30]) (by decide)).trans hNibble
          have q13 : q.getReg .x13 = BitVec.ofNat 64 b.count - 19#64 := (hMid.regs .x13 (by decide)).trans vbuf.count
          have q7 : q.getReg .x7 = c.rank := (hMid.regs .x7 (by decide)).trans vrank
          have zerosShift := wordCountBits pref.zeros (by omega)
          have amount : (BitVec.ofNat 64 pref.zeros <<< 1) + 1#64 = BitVec.ofNat 64 (2 * pref.zeros + 1) := by
            rw [bv_ofNat_shl, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            congr 1; omega
          have ybuf : BufferAt y { b with bits := pref.bits >>> pref.zeros, count := b.count - (2 * pref.zeros + 1) } := by
            refine ⟨(hPayload.regs .x14 (by decide)).trans ((hMid.regs .x14 (by decide)).trans vbuf.ptr), ?_, ?_,
              by change b.count - (2 * pref.zeros + 1) ≤ 50; omega, vbuf.idx,
              (hPayload.regs .x15 (by decide)).trans ((hNibble.regs .x15 (by decide)).trans w15)⟩
            · simp only [y, traceState, SymState.toState_getReg, symNonunitEnd.res, RegFile.get, E.eval, BinOp.eval,
                q12, q30, zerosShift]
            · simp only [y, traceState, SymState.toState_getReg, symNonunitEnd.res, RegFile.get, E.eval, BinOp.eval,
                q13, q30, show (1#64 : Word).toNat % 64 = 1 from rfl, amount, countBias_sub _ _ hcount]
          obtain ⟨t, hEnd, tpc, t31⟩ := nextGap code y ypc n hn
            ((hPayload.regs .x31 (by decide)).trans ((hMid.regs .x31 (by decide)).trans vrem))
          have full := ((hPre.trans (hMid.mono (by decide))).trans (hPayload.mono (by decide))).trans (hEnd.mono (by decide))
          refine ⟨t, extra + 22 + pref.cost, full.of_eq ?_, ?_, tpc,
            bufferPreserved hEnd ybuf (by decide) (by decide) (by decide) (by decide), ?_, t31⟩
          · change extra + 2 + (1 + (pref.cost + 6)) + 11 + 2 = extra + 22 + pref.cost; omega
          · change c.cost + extra + 22 + pref.cost = c.cost + (extra + 22 + pref.cost); omega
          · rw [hEnd.regs .x7 (by decide)]
            simp only [y, traceState, SymState.toState_getReg, symNonunitEnd.res, RegFile.get, E.eval, BinOp.eval,
              q7, q12, q30, zerosShift, BitVec.add_assoc, BitVec.sub_eq_add_neg, negOne]
        · simp [hcount] at h

private theorem walkRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) :
    ∀ (n : Nat) (c out : VerifyGamma.Cursor) (s : MachineState), n < 256 →
      VerifyGamma.gammaWalk n c = some out → s.pc = offset base (if n = 0 then 23 else 15) →
      BufferAt s c.buffer → s.getReg .x7 = c.rank → s.getReg .x31 = BitVec.ofNat 64 n → VerifySelTableAt s →
      ∃ t k, Run Clob image s t k ∧ out.cost = c.cost + k ∧ t.pc = offset base 23 ∧ t.getReg .x7 = out.rank := by
  intro n
  induction n with
  | zero =>
    intro c out s hn h pc buf rank rem tab
    cases h
    exact ⟨s, 0, ⟨Steps.refl _, fun _ _ => rfl, fun _ => rfl⟩, by simp, pc, rank⟩
  | succ n ih =>
    intro c out s hn h pc buf rank rem tab
    cases hg : VerifyGamma.gammaAdvance c with
    | none => simp [VerifyGamma.gammaWalk, hg] at h
    | some mid =>
      obtain ⟨u, k₁, run₁, cost₁, upc, ubuf, urank, urem⟩ :=
        gapRun code n (by omega) s c mid hg (by simpa using pc) buf rank rem tab
      obtain ⟨t, k₂, run₂, cost₂, tpc, trank⟩ :=
        ih mid out u (by omega) (by simpa [VerifyGamma.gammaWalk, hg] using h) upc ubuf urank urem (run₁.table tab)
      exact ⟨t, k₁ + k₂, run₁.trans run₂, by omega, tpc, trank⟩

/-- The buffered decoder returns the checked selector rank with no memory writes. -/
theorem selectRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = offset base 2) (block : s.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 256)))
    (pos : s.getReg .x28 = (VerifyGamma.gammaAnchor (k / 256)).pos) (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 + VerifyGamma.gammaMaxGapCycles ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨ip, out, spec, hout, cost⟩ := VerifyGamma.gammaLookup_spec k hk
  obtain ⟨u, uRun, upc, upos, urank, urem⟩ := anchorRun code k hk pc block idx pos tab
  have doReturn (v : MachineState) (n : Nat) (run : Run Clob image s v n)
      (vpc : v.pc = offset base 23) (vr : (v.getReg .x7).toNat = d180Sel k) (hn : n ≤ 4173) :
      ∃ t n, Steps image s n n t ∧ n ≤ 4 + VerifyGamma.gammaMaxGapCycles ∧
        t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
        RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    have hf : fetch image v = some (.base (.JALR .x0 .x5 0#12)) :=
      (bodyFetch code 23 (by decide) _ rfl v vpc).trans rfl
    let t := v.setPC (v.getReg .x5 &&& ~~~1#64)
    have st : Steps image v 1 1 t := Steps.step hf
      (by simp [t, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12])
      (Steps.refl _)
    have ht := run.trans ((Run.setPC (clob := Clob) st))
    exact ⟨t, n+1, ht.steps, by unfold VerifyGamma.gammaMaxGapCycles; omega,
      by change v.getReg .x5 &&& ~~~1#64 = _; rw [run.regs .x5 (by decide)],
      by simpa [t, MachineState.getReg_setPC] using vr, ht.regs, ht.mem⟩
  cases hrem : k % 256 with
  | zero =>
      have eq : VerifyGamma.anchorCursor (k / 256) = out := by simpa [VerifyGamma.gammaWalk, hrem] using spec
      rw [← eq] at hout
      exact doReturn u 3 uRun (by simpa [hrem] using upc) (by rw [urank]; exact hout) (by decide)
  | succ n =>
      obtain ⟨v, rv, vpc, vbuf⟩ := bufferInit code u _ ip (by simpa [hrem] using upc) upos
        ((uRun.regs .x2 (by decide)).trans hbase) (uRun.table tab)
      have pre := uRun.trans (rv.mono (by decide))
      obtain ⟨w, n', wRun, wcost, wpc, wrank⟩ := walkRun code (n + 1) _ out v (by omega)
        (by simpa only [hrem] using spec) vpc vbuf
        ((rv.regs .x7 (by decide)).trans urank) ((rv.regs .x31 (by decide)).trans (by simpa [hrem] using urem))
        (pre.table tab)
      exact doReturn w _ (pre.trans wRun) wpc (by rw [wrank, hout]) (by unfold VerifyGamma.anchorCursor at wcost; dsimp at wcost; omega)

end ShrincsGolfCandidate.Bgs4.TV.Machine.GammaSelectVerify
