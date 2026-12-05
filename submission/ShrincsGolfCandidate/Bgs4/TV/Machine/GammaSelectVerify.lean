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

def Clob : List Reg := [.x7, .x10, .x12, .x14, .x28, .x30, .x31]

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
    (h : Run clob image s t n) (ht : VerifySelTableAt s) : VerifySelTableAt t :=
  ht.of_getMem_eq fun a _ => h.mem a

private theorem Run.setReg {clob : List Reg} {image : Image} {s : MachineState} {r : Reg} {v p : Word}
    (h : Steps image s 1 1 ((s.setReg r v).setPC p)) (hr : r ∈ clob) :
    Run clob image s ((s.setReg r v).setPC p) 1 :=
  ⟨h, (setReg_regsPreserved hr s v).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun _ => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

private theorem Run.setPC {clob : List Reg} {image : Image} {s : MachineState} {p : Word}
    (h : Steps image s 1 1 (s.setPC p)) : Run clob image s (s.setPC p) 1 :=
  ⟨h, setPC_regsPreserved clob _ _, fun _ => rfl⟩

private theorem tableAccess (i w : Nat) (hi : i < 1732) (hw : i + w ≤ 1732)
    (hal : (VERIFY_SEL_LO + i) % w = 0) : accessValid (VERIFY_SEL_BASE + BitVec.ofNat 64 i) w = true := by
  apply accessValid_of_nat
  · rw [verify_sel_addr_toNat i hi]
    unfold VERIFY_SEL_LO MEMORY_BYTES at *
    omega
  · rwa [verify_sel_addr_toNat i hi]

private theorem tableByte {s : MachineState} (h : VerifySelTableAt s) (i : Nat) (hi : i < 1732) :
    s.getByte (VERIFY_SEL_BASE + BitVec.ofNat 64 i) = prunedVerifyGammaByte i :=
  (h i hi).trans (prunedVerifyGammaByte_eq i hi).symm

private def frag (i n : Nat) : List (BitVec 32) := (gammaSelectVerifyCode.drop i).take n

/-- The two anchor-address instructions run in the caller's free slots. The
    appended body uses the original instruction indices starting at two. -/
private theorem bodySub {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (i len : Nat) (hi : 2 ≤ i) (hlen : i + len ≤ 39) :
    CodeAt image (offset base i) (frag i len) := by
  have hc : (gammaSelectVerifyCode.drop 2).length = 37 := rfl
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

private theorem shr3 (p : Word) : p >>> 3 = BitVec.ofNat 64 (p.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt
    (lt_of_le_of_lt (Nat.div_le_self _ _) p.isLt)]

private theorem word_nonzero {n : Nat} (hn : n < 128) (hpos : n ≠ 0) :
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
    (hi : i + 2 ≤ 1732) (hal : i % 2 = 0) :
    s.getHalfword (VERIFY_SEL_BASE + BitVec.ofNat 64 i) = VerifyGamma.gammaHalfword i := by
  apply BitVec.eq_of_toNat_eq
  rw [getHalfword_toNat_bytes s _ (by rw [verify_sel_addr_toNat _ (by omega)]; unfold VERIFY_SEL_LO; omega)]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1]
  rw [tableByte tab i (by omega), tableByte tab (i + 1) (by omega)]
  rw [VerifyGamma.gammaHalfword, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (prunedVerifyGammaByte i).isLt,
    Nat.shiftLeft_eq]
  omega

private theorem word_mod128 (k : Nat) (hk : k < 5352) :
    BitVec.ofNat 64 k &&& 127#64 = BitVec.ofNat 64 (k % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : k % 128 < 2 ^ 64)]
  change k &&& 127 = k % 128
  exact Nat.and_two_pow_sub_one_eq_mod k 7

/-- Loads the anchor's bit position and leaves the anchor address in x7. -/
theorem prepareAnchor {image : Image} {base : Word}
    (code : CodeAt image base (frag 0 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = base) (block : s.getReg .x7 = BitVec.ofNat 64 (4 * (k / 128)))
    (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = offset base 2 ∧
      t.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)) ∧
      t.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos ∧
      RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let i := 4 * (k / 128)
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
  have hi : i < 168 := by dsimp [i]; omega
  have st2 := Steps.of_lhu fetch1 (by
    rw [addr1']
    exact tableAccess (i + 2) 2 (by omega) (by omega) (by unfold VERIFY_SEL_LO; dsimp only [i]; omega))
  set s2 := (s1.setReg .x28 ((s1.getHalfword (s1.getReg .x7 + signExtend12 2#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run [.x7, .x28] image s s2 2 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 1 1
  have pos2 : s2.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos := by
    change ((s1.setReg .x28 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1',
      tableHalfword (run1.table tab) _ (by omega) (by dsimp [i]; omega)]
    rfl
  exact ⟨s2, run2.steps, pc2, addr1, pos2, run2.regs, run2.mem⟩

private theorem anchorRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) {s : MachineState}
    (k : Nat) (hk : k < 5352) (pc2 : s.pc = offset base 2)
    (block : s.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (pos : s.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos) (tab : VerifySelTableAt s) :
    ∃ t, Run Clob image s t 3 ∧
      t.pc = (if k % 128 = 0 then offset base 30 else offset base 5) ∧
      t.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos ∧
      t.getReg .x7 = (VerifyGamma.gammaAnchor (k / 128)).rank ∧ t.getReg .x31 = BitVec.ofNat 64 (k % 128) := by
  let i := 4 * (k / 128)
  have hi : i < 168 := by dsimp [i]; omega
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
  have rank3 : s3.getReg .x7 = (VerifyGamma.gammaAnchor (k / 128)).rank := by
    change ((s.setReg .x7 _).setPC _).getReg .x7 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr2,
      tableHalfword tab _ (by omega) (by dsimp [i]; omega)]
    rfl
  have pos3 : s3.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos := pos
  have idx3 : s3.getReg .x31 = BitVec.ofNat 64 k := idx
  have subF : CodeAt image (offset base 3) (frag 3 2) := bodySub code 3 2 (by decide) (by decide)
  have st4 := symRun_reloc symAnchorFinish rfl subF s3 pc3 trivial
  set s4 := symAnchorFinish.res.st.toState s3 (symAnchorFinish.res.pc.eval s3 + (offset base 3 - 0x1000#64))
  have run4' : Run [.x31] image s3 s4 2 :=
    ⟨st4, symRegs (r := symAnchorFinish.res) rfl, SymState.memEq_of_nil (st := symAnchorFinish.res.st) rfl s3 _⟩
  refine ⟨s4, run3.trans (run4'.mono (by intro r; cases r <;> decide)), ?_,
    (run4'.regs .x28 (by decide)).trans pos3, (run4'.regs .x7 (by decide)).trans rank3, ?_⟩
  · simp only [s4, SymState.toState_pc, symAnchorFinish.res, E.eval, BinOp.eval, CmpOp.eval, idx3, word_mod128 k hk]
    by_cases hz : k % 128 = 0
    · simp only [hz, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact relocate base 3 108#64
    · simp only [hz, beq_eq_false_iff_ne.mpr (word_nonzero (n := k % 128) (by omega) hz), Bool.false_eq_true, ↓reduceIte]
      exact relocate base 3 8#64
  · simp only [s4, SymState.toState_getReg, symAnchorFinish.res, RegFile.get, E.eval, BinOp.eval, idx3, word_mod128 k hk]


private def readerPC (suffix : Bool) : Nat := if suffix then 20 else 12
private def refillPC (suffix : Bool) : Nat := if suffix then 35 else 31
private def readerClob : List Reg := [.x12, .x14, .x28]
private def decodeClob : List Reg := [.x10, .x12, .x14, .x28, .x30]

private def BufferAt (s : MachineState) (b : VerifyGamma.Buffer) : Prop :=
  s.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 b.index ∧ s.getReg .x12 = b.bits

shrincs_block syReadPrefix := symRun {} (frag 12 3) 0x1000#64 4
shrincs_block syReadSuffix := symRun {} (frag 20 3) 0x1000#64 4
shrincs_block syRefillPrefix := symRun {} (frag 31 1) 0x1000#64 2
shrincs_block syRefillPrefixTail := symRun {} (frag 33 2) 0x1000#64 3
shrincs_block syRefillSuffix := symRun {} (frag 35 1) 0x1000#64 2
shrincs_block syRefillSuffixTail := symRun {} (frag 37 2) 0x1000#64 3

private def readResult (suffix : Bool) : Result :=
  if suffix then syReadSuffix.res else syReadPrefix.res
private def refillResult (suffix : Bool) : Result :=
  if suffix then syRefillSuffix.res else syRefillPrefix.res

private theorem readerBlock {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (suffix : Bool) (s : MachineState) (b : VerifyGamma.Buffer)
    (pc : s.pc = offset base (readerPC suffix)) (buf : BufferAt s b) :
    ∃ t, Run readerClob image s t 3 ∧
      t.pc = (if b.bits >>> 1 = 0#64 then offset base (refillPC suffix) else offset base (readerPC suffix + 3)) ∧
      BufferAt t ⟨b.index, b.bits >>> 1⟩ ∧ t.getReg .x28 = b.bits &&& 1#64 := by
  let r := readResult suffix
  let t := r.st.toState s (r.pc.eval s + (offset base (readerPC suffix) - 0x1000#64))
  have step : Steps image s 3 3 t := by
    cases suffix
    · exact symRun_reloc syReadPrefix rfl (bodySub code 12 3 (by decide) (by decide)) s pc trivial
    · exact symRun_reloc syReadSuffix rfl (bodySub code 20 3 (by decide) (by decide)) s pc trivial
  have regs : regFilePreserved [.x12, .x28] r.st.regs = true := by cases suffix <;> rfl
  have mem : r.st.mem = [] := by cases suffix <;> rfl
  refine ⟨t, ⟨step, symRegs (r := r) regs |>.mono (by decide), SymState.memEq_of_nil mem s _⟩, ?_, ?_, ?_⟩
  · cases suffix <;>
      simp only [t, r, readResult, readerPC, refillPC, Bool.false_eq_true, ↓reduceIte,
        SymState.toState_pc, syReadPrefix.res, syReadSuffix.res, E.eval, BinOp.eval, CmpOp.eval, buf.2, show (1#64 : Word).toNat % 64 = 1 from rfl]
    all_goals
      by_cases h : b.bits >>> 1 = 0#64
      · simp only [h, beq_self_eq_true, ↓reduceIte]
        first | exact relocate base 12 76#64 | exact relocate base 20 60#64
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        first | exact relocate base 12 12#64 | exact relocate base 20 12#64
  · refine ⟨(symRegs (r := r) regs .x14 (by decide : Reg.x14 ∉ [.x12, .x28])).trans buf.1, ?_⟩
    all_goals cases suffix <;> simp only [t, r, readResult, ↓reduceIte, Bool.false_eq_true,
      SymState.toState_getReg, syReadPrefix.res, syReadSuffix.res, RegFile.get, E.eval, BinOp.eval, buf.2] <;> rfl
  · cases suffix <;> simp only [t, r, readResult, ↓reduceIte, Bool.false_eq_true,
      SymState.toState_getReg, syReadPrefix.res, syReadSuffix.res, RegFile.get, E.eval, BinOp.eval, buf.2]

private def traceState (base : Word) (i : Nat) (s : MachineState) (r : Result) : MachineState :=
  r.st.toState s (r.pc.eval s + (offset base i - 0x1000#64))

private theorem traceRun {image : Image} {base : Word} {i n : Nat} {s : MachineState} {r : Result}
    {clob : List Reg} (step : Steps image s n n (traceState base i s r))
    (regs : regFilePreserved clob r.st.regs = true) (mem : r.st.mem = []) :
    Run clob image s (traceState base i s r) n :=
  ⟨step, symRegs (r := r) regs, SymState.memEq_of_nil mem s _⟩

private theorem loadBufferByte {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (i j : Nat) (hj : j < 1564) (hi : 2 ≤ i)
    (hw : (gammaSelectVerifyCode.drop 2)[i - 2]? = some 0x0a874603#32)
    (s : MachineState) (pc : s.pc = offset base i)
    (ptr : s.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 j) (tab : VerifySelTableAt s) :
    ∃ t, Run [.x12] image s t 1 ∧ t.pc = offset base (i + 1) ∧
      t.getReg .x12 = (prunedVerifyGammaByte (168 + j)).zeroExtend 64 := by
  have addr : s.getReg .x14 + signExtend12 168#12 = VERIFY_SEL_BASE + BitVec.ofNat 64 (168 + j) := by
    rw [ptr, BitVec.add_assoc, show signExtend12 168#12 = BitVec.ofNat 64 168 from rfl, bv_ofNat_add, Nat.add_comm j]
  have fetch1 : fetch image s = some (.base (.LBU .x12 .x14 168#12)) :=
    (bodyFetch code i hi _ hw s pc).trans rfl
  have st := Steps.of_lbu fetch1 (by rw [addr]; exact tableAccess (168+j) 1 (by omega) (by omega) (by omega))
  set t := (s.setReg .x12 ((s.getByte (s.getReg .x14 + signExtend12 168#12)).zeroExtend 64)).setPC (s.pc + 4#64)
  refine ⟨t, Run.setReg st (by decide), ?_, ?_⟩
  · change s.pc + 4#64 = _
    rw [pc]; exact offset_add base i 1
  · change ((s.setReg .x12 _).setPC _).getReg .x12 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr,
      tableByte tab (168 + j) (by omega)]

private theorem refillBlock {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (suffix : Bool) (s : MachineState) (j : Nat) (hj : j + 1 < 1564)
    (pc : s.pc = offset base (refillPC suffix))
    (ptr : s.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 j) (tab : VerifySelTableAt s) :
    ∃ t, Run readerClob image s t 4 ∧ t.pc = offset base (readerPC suffix) ∧
      BufferAt t ⟨j + 1, VerifyGamma.byteWithSentinel (j + 1)⟩ := by
  let r := refillResult suffix
  let u := traceState base (refillPC suffix) s r
  have step : Steps image s 1 1 u := by
    cases suffix
    · exact symRun_reloc syRefillPrefix rfl (bodySub code 31 1 (by decide) (by decide)) s pc trivial
    · exact symRun_reloc syRefillSuffix rfl (bodySub code 35 1 (by decide) (by decide)) s pc trivial
  have regs : regFilePreserved [.x14] r.st.regs = true := by cases suffix <;> rfl
  have mem : r.st.mem = [] := by cases suffix <;> rfl
  have pre := traceRun step regs mem
  have upc : u.pc = offset base (refillPC suffix + 1) := by
    cases suffix
    · exact relocate base 31 4#64
    · exact relocate base 35 4#64
  have uptr : u.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (j+1) := by
    cases suffix <;> simp only [u, traceState, r, refillResult, ↓reduceIte, Bool.false_eq_true,
      SymState.toState_getReg, syRefillPrefix.res, syRefillSuffix.res, RegFile.get, E.eval, BinOp.eval, ptr]
    all_goals rw [BitVec.add_assoc, bv_ofNat_add]
  obtain ⟨v, ld, vpc, vdata⟩ := loadBufferByte code (refillPC suffix + 1) (j+1) hj
    (by cases suffix <;> decide) (by cases suffix <;> rfl) u upc uptr (pre.table tab)
  let r' := if suffix then syRefillSuffixTail.res else syRefillPrefixTail.res
  let t := traceState base (refillPC suffix + 2) v r'
  have step' : Steps image v 2 2 t := by
    cases suffix
    · exact symRun_reloc syRefillPrefixTail rfl (bodySub code 33 2 (by decide) (by decide)) v vpc trivial
    · exact symRun_reloc syRefillSuffixTail rfl (bodySub code 37 2 (by decide) (by decide)) v vpc trivial
  have regs' : regFilePreserved [.x12] r'.st.regs = true := by cases suffix <;> rfl
  have mem' : r'.st.mem = [] := by cases suffix <;> rfl
  have tail := traceRun step' regs' mem'
  refine ⟨t, ((pre.mono (clob' := readerClob) (by decide)).trans (ld.mono (by decide))).trans (tail.mono (by decide)),
    ?_, (tail.regs .x14 (by decide)).trans ((ld.regs .x14 (by decide)).trans uptr), ?_⟩
  · cases suffix
    · exact relocate base 33 (-84#64)
    · exact relocate base 37 (-68#64)
  · cases suffix <;> simp only [t, traceState, r', ↓reduceIte, Bool.false_eq_true, SymState.toState_getReg,
      syRefillPrefixTail.res, syRefillSuffixTail.res, RegFile.get, E.eval, BinOp.eval, vdata, VerifyGamma.byteWithSentinel]

private theorem sentinel_nonzero (b : BitVec 8) :
    (b.zeroExtend 64 ||| 256#64) >>> 1 ≠ 0#64 := by
  have h : ∀ b : BitVec 8, (b.zeroExtend 64 ||| 256#64) >>> 1 ≠ 0#64 := by decide
  exact h b

private theorem readBit {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (suffix : Bool) (s : MachineState) (b : VerifyGamma.Buffer) (out : VerifyGamma.Read)
    (pc : s.pc = offset base (readerPC suffix)) (buf : BufferAt s b) (tab : VerifySelTableAt s)
    (result : VerifyGamma.takeBit b = some out) :
    ∃ t, Run readerClob image s t out.cost ∧ t.pc = offset base (readerPC suffix + 3) ∧
      BufferAt t out.buffer ∧ t.getReg .x28 = out.bit := by
  obtain ⟨u, hrun, upc, ubuf, ubit⟩ := readerBlock code suffix s b pc buf
  unfold VerifyGamma.takeBit at result
  by_cases bz : b.bits >>> 1 = 0#64
  · rw [if_pos bz] at result
    by_cases hj : b.index + 1 < 1564
    · rw [if_pos hj] at result
      have hpc : u.pc = offset base (refillPC suffix) := by simpa [bz] using upc
      obtain ⟨v, hrun2, vpc, vbuf⟩ := refillBlock code suffix u b.index hj hpc ubuf.1 (hrun.table tab)
      obtain ⟨t, hrun3, tpc, tbuf, tbit⟩ := readerBlock code suffix v _ vpc vbuf
      have nz : VerifyGamma.byteWithSentinel (b.index + 1) >>> 1 ≠ 0#64 := sentinel_nonzero _
      cases result
      exact ⟨t, (hrun.trans hrun2).trans hrun3, by simpa [nz] using tpc, tbuf, tbit⟩
    · simp [hj] at result
  · rw [if_neg bz] at result
    cases result
    exact ⟨u, hrun, by simpa [bz] using upc, ubuf, ubit⟩

private theorem Run.buffer {clob : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    (h : Run clob image s t n) {b : VerifyGamma.Buffer} (buf : BufferAt s b)
    (h14 : Reg.x14 ∉ clob) (h12 : Reg.x12 ∉ clob) : BufferAt t b :=
  ⟨(h.regs .x14 h14).trans buf.1, (h.regs .x12 h12).trans buf.2⟩

private theorem widenRun {clob : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    (h : Run clob image s t n) (hs : clob ⊆ Clob) : Run Clob image s t n := h.mono hs

shrincs_block syPrefixTest := symRun {} (frag 15 1) 0x1000#64 2
shrincs_block syPrefixGrow := symRun {} (frag 16 2) 0x1000#64 3
shrincs_block sySuffixNext := symRun {} (frag 23 4) 0x1000#64 5
shrincs_block syGapStart := symRun {} (frag 11 1) 0x1000#64 2
shrincs_block syGapSeed := symRun {} (frag 18 2) 0x1000#64 3
shrincs_block syGapSum := symRun {} (frag 27 3) 0x1000#64 4
shrincs_block syBufferInit := symRun {} (frag 5 3) 0x1000#64 4
shrincs_block syBufferInitTail := symRun {} (frag 9 2) 0x1000#64 3

private theorem prefixRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) :
    ∀ (fuel : Nat) (z : Word) (b : VerifyGamma.Buffer) (out : VerifyGamma.Prefix) (s : MachineState),
      VerifyGamma.scanPrefix fuel z b = some out → s.pc = offset base 12 → BufferAt s b →
      s.getReg .x30 = z → VerifySelTableAt s →
      ∃ t, Run decodeClob image s t out.cost ∧ t.pc = offset base 18 ∧ BufferAt t out.buffer ∧ t.getReg .x30 = out.zeros := by
  intro fuel
  induction fuel with
  | zero => intro z b out s h; simp [VerifyGamma.scanPrefix] at h
  | succ fuel ih =>
    intro z b out s result pc buf zero tab
    cases hb : VerifyGamma.takeBit b with
    | none => simp [VerifyGamma.scanPrefix, hb] at result
    | some rb =>
      obtain ⟨u, hread, upc, ubuf, ubit⟩ := readBit code false s b rb pc buf tab hb
      have uz : u.getReg .x30 = z := (hread.regs .x30 (by decide)).trans zero
      have test := traceRun (clob := [])
        (symRun_reloc syPrefixTest rfl (bodySub code 15 1 (by decide) (by decide)) u upc trivial) rfl rfl
      let v := traceState base 15 u syPrefixTest.res
      have vbuf := test.buffer ubuf (by decide) (by decide)
      have vz : v.getReg .x30 = z := (test.regs .x30 (by decide)).trans uz
      have vpc : v.pc = if rb.bit = 0#64 then offset base 16 else offset base 18 := by
        simp only [v, traceState, SymState.toState_pc, syPrefixTest.res, E.eval, CmpOp.eval, ubit]
        by_cases nz : rb.bit = 0#64
        · simp only [nz, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact relocate base 15 4#64
        · simp only [nz, beq_eq_false_iff_ne.mpr nz, Bool.not_false, bne_iff_ne.mpr nz, ↓reduceIte]
          exact relocate base 15 12#64
      have hpre := (hread.mono (clob' := decodeClob) (by decide)).trans (test.mono (clob' := decodeClob) (by decide))
      simp only [VerifyGamma.scanPrefix, hb, Option.bind_some] at result
      by_cases hz : rb.bit = 0#64
      · rw [if_pos hz] at result
        have vpc' : v.pc = offset base 16 := by simpa [hz] using vpc
        have grow := traceRun (clob := [.x30])
          (symRun_reloc syPrefixGrow rfl (bodySub code 16 2 (by decide) (by decide)) v vpc' trivial) rfl rfl
        let w := traceState base 16 v syPrefixGrow.res
        have wpc : w.pc = offset base 12 := relocate base 16 (-16#64)
        have wz : w.getReg .x30 = z + 1 := by
          simp only [w, traceState, SymState.toState_getReg, syPrefixGrow.res, RegFile.get, E.eval, BinOp.eval, vz]
          rfl
        cases hrec : VerifyGamma.scanPrefix fuel (z + 1#64) rb.buffer with
        | none => simp [hrec] at result
        | some rest =>
          rw [hrec] at result
          cases result
          obtain ⟨t, hrest, htpc, htb, htz⟩ := ih _ _ _ w hrec wpc
            (grow.buffer vbuf (by decide) (by decide)) wz (grow.table (hpre.table tab))
          exact ⟨t, ((hpre.trans (grow.mono (clob' := decodeClob) (by decide))).trans hrest).of_eq (by rfl), htpc, htb, htz⟩
      · rw [if_neg hz] at result
        cases result
        exact ⟨v, hpre, by simpa [hz] using vpc, vbuf, vz⟩

private theorem word_nonzero64 {n : Nat} (hn : n < 2 ^ 64) (hpos : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have h' := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt hn] at h'
  exact hpos h'

private theorem wordDec (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc]
  change BitVec.ofNat 64 n + 0#64 = _
  exact BitVec.add_zero _

private theorem suffixRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) :
    ∀ (n : Nat) (acc : Word) (b : VerifyGamma.Buffer) (out : VerifyGamma.Suffix) (s : MachineState),
      n < 2 ^ 64 → VerifyGamma.scanSuffix n acc b = some out →
      s.pc = offset base (if n = 0 then 27 else 20) → BufferAt s b →
      s.getReg .x30 = BitVec.ofNat 64 n → s.getReg .x10 = acc → VerifySelTableAt s →
      ∃ t, Run decodeClob image s t out.cost ∧ t.pc = offset base 27 ∧ BufferAt t out.buffer ∧ t.getReg .x10 = out.rankGap := by
  intro n
  induction n with
  | zero =>
    intro acc b out s _ result pc buf _ ha tab
    cases result
    exact ⟨s, ⟨Steps.refl _, fun _ _ => rfl, fun _ => rfl⟩, pc, buf, ha⟩
  | succ n ih =>
    intro acc b out s hn result pc buf hnreg ha tab
    cases hb : VerifyGamma.takeBit b with
    | none => simp [VerifyGamma.scanSuffix, hb] at result
    | some rb =>
      obtain ⟨u, hread, upc, ubuf, ubit⟩ := readBit code true s b rb pc buf tab hb
      have un : u.getReg .x30 = BitVec.ofNat 64 (n + 1) := (hread.regs .x30 (by decide)).trans hnreg
      have ua : u.getReg .x10 = acc := (hread.regs .x10 (by decide)).trans ha
      have next := traceRun (clob := [.x10, .x30])
        (symRun_reloc sySuffixNext rfl (bodySub code 23 4 (by decide) (by decide)) u upc trivial) rfl rfl
      let v := traceState base 23 u sySuffixNext.res
      have vn : v.getReg .x30 = BitVec.ofNat 64 n := by
        simp only [v, traceState, SymState.toState_getReg, sySuffixNext.res, RegFile.get, E.eval, BinOp.eval, un]
        exact wordDec n
      have va : v.getReg .x10 = (acc <<< 1) ||| rb.bit := by
        simp only [v, traceState, SymState.toState_getReg, sySuffixNext.res, RegFile.get, E.eval, BinOp.eval, ua, ubit]
        rfl
      have vpc : v.pc = offset base (if n = 0 then 27 else 20) := by
        simp only [v, traceState, SymState.toState_pc, sySuffixNext.res, E.eval, BinOp.eval, un, CmpOp.eval, wordDec n]
        by_cases hz : n = 0
        · subst n; simp only [decide_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
          exact relocate base 23 16#64
        · simp only [hz, bne_iff_ne.mpr (word_nonzero64 (by omega) hz), ↓reduceIte]
          exact relocate base 23 (-12#64)
      have pre := (hread.mono (clob' := decodeClob) (by decide)).trans (next.mono (clob' := decodeClob) (by decide))
      cases hs : VerifyGamma.scanSuffix n ((acc <<< 1) ||| rb.bit) rb.buffer with
      | none => simp [VerifyGamma.scanSuffix, hb, hs] at result
      | some rest =>
        have he : { rest with cost := rb.cost + 4 + rest.cost } = out := by
          simpa only [VerifyGamma.scanSuffix, hb, hs, Option.bind_some, Option.map_some, Option.some.injEq] using result
        subst out
        obtain ⟨t, hrest, tpc, tbuf, ta⟩ := ih _ _ _ v (by omega) hs vpc
          (next.buffer ubuf (by decide) (by decide)) vn va (pre.table tab)
        exact ⟨t, pre.trans hrest, tpc, tbuf, ta⟩

private theorem gapRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (n : Nat) (hn : n + 1 < 128) (s : MachineState) (c out : VerifyGamma.Cursor)
    (result : VerifyGamma.gammaAdvance c = some out) (pc : s.pc = offset base 11)
    (buf : BufferAt s c.buffer) (rank : s.getReg .x7 = c.rank)
    (rem : s.getReg .x31 = BitVec.ofNat 64 (n + 1)) (tab : VerifySelTableAt s) :
    ∃ t k, Run Clob image s t k ∧ out.cost = c.cost + k ∧
      t.pc = offset base (if n = 0 then 30 else 11) ∧
      BufferAt t out.buffer ∧ t.getReg .x7 = out.rank ∧ t.getReg .x31 = BitVec.ofNat 64 n := by
  cases hp : VerifyGamma.scanPrefix 10 0#64 c.buffer with
  | none => simp [VerifyGamma.gammaAdvance, hp] at result
  | some pref =>
    cases hs : VerifyGamma.scanSuffix pref.zeros.toNat 1#64 pref.buffer with
    | none => simp [VerifyGamma.gammaAdvance, hp, hs] at result
    | some gap =>
      have ho : (⟨gap.buffer, c.rank + gap.rankGap, c.cost + (6 + pref.cost + gap.cost)⟩ : VerifyGamma.Cursor) = out := by
        simpa [VerifyGamma.gammaAdvance, hp, hs] using result
      subst out
      have start := traceRun (clob := [.x30])
        (symRun_reloc syGapStart rfl (bodySub code 11 1 (by decide) (by decide)) s pc trivial) rfl rfl
      let a := traceState base 11 s syGapStart.res
      have apc : a.pc = offset base 12 := relocate base 11 4#64
      obtain ⟨b, hprefix, bpc, bbuf, bn⟩ := prefixRun code 10 0 _ pref a hp apc
        (start.buffer buf (by decide) (by decide)) rfl (start.table tab)
      have seed := traceRun (clob := [.x10])
        (symRun_reloc syGapSeed rfl (bodySub code 18 2 (by decide) (by decide)) b bpc trivial) rfl rfl
      let u := traceState base 18 b syGapSeed.res
      have un : u.getReg .x30 = BitVec.ofNat 64 pref.zeros.toNat := by
        rw [seed.regs .x30 (by decide), bn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have upc : u.pc = offset base (if pref.zeros.toNat = 0 then 27 else 20) := by
        simp only [u, traceState, SymState.toState_pc, syGapSeed.res, E.eval, CmpOp.eval, bn]
        by_cases hz : pref.zeros.toNat = 0
        · have hz' : pref.zeros = 0#64 := BitVec.eq_of_toNat_eq hz
          simp only [hz, hz', beq_self_eq_true, ↓reduceIte]
          exact relocate base 18 36#64
        · have hz' : pref.zeros ≠ 0#64 := fun h => hz (congrArg BitVec.toNat h)
          simp only [hz, beq_eq_false_iff_ne.mpr hz', Bool.false_eq_true, ↓reduceIte]
          exact relocate base 18 8#64
      have hpre := ((start.mono (clob' := decodeClob) (by decide)).trans hprefix).trans (seed.mono (clob' := decodeClob) (by decide))
      obtain ⟨v, finish, vpc, vbuf, vg⟩ := suffixRun code _ 1 _ gap u pref.zeros.isLt hs upc
        (seed.buffer bbuf (by decide) (by decide)) un rfl (hpre.table tab)
      have both := hpre.trans finish
      have vrank := (both.regs .x7 (by decide)).trans rank
      have vrem := (both.regs .x31 (by decide)).trans rem
      have sum := traceRun (clob := [.x7, .x31])
        (symRun_reloc syGapSum rfl (bodySub code 27 3 (by decide) (by decide)) v vpc trivial) rfl rfl
      let t := traceState base 27 v syGapSum.res
      refine ⟨t, _, (widenRun both (by decide)).trans (widenRun sum (by decide)), ?_, ?_,
        sum.buffer vbuf (by decide) (by decide), ?_, ?_⟩
      · change c.cost + (6 + pref.cost + gap.cost) = c.cost + (1 + pref.cost + 2 + gap.cost + 3)
        omega
      · simp only [t, traceState, SymState.toState_pc, syGapSum.res, E.eval, BinOp.eval, CmpOp.eval,
          vrem, wordDec n]
        by_cases hz : n = 0
        · subst n; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact relocate base 27 12#64
        · simp only [hz, bne_iff_ne.mpr (word_nonzero64 (by omega) hz), ↓reduceIte]
          exact relocate base 27 (-64#64)
      · simp only [t, traceState, SymState.toState_getReg, syGapSum.res, RegFile.get, E.eval, BinOp.eval, vrank, vg]
      · simp only [t, traceState, SymState.toState_getReg, syGapSum.res, RegFile.get, E.eval, BinOp.eval,
          vrem, wordDec n]

private theorem walkRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) :
    ∀ (n : Nat) (c out : VerifyGamma.Cursor) (s : MachineState), n < 128 →
      VerifyGamma.gammaWalk n c = some out → s.pc = offset base (if n = 0 then 30 else 11) →
      BufferAt s c.buffer → s.getReg .x7 = c.rank → s.getReg .x31 = BitVec.ofNat 64 n → VerifySelTableAt s →
      ∃ t k, Run Clob image s t k ∧ out.cost = c.cost + k ∧ t.pc = offset base 30 ∧ t.getReg .x7 = out.rank := by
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
        gapRun code n hn s c mid hg (by simpa using pc) buf rank rem tab
      obtain ⟨t, k₂, run₂, cost₂, tpc, trank⟩ :=
        ih mid out u (by omega) (by simpa [VerifyGamma.gammaWalk, hg] using h) upc ubuf urank urem (run₁.table tab)
      exact ⟨t, k₁ + k₂, run₁.trans run₂, by omega, tpc, trank⟩

private theorem bufferInit {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2))
    (s : MachineState) (p : Word) (hp : p.toNat / 8 < 1564) (pc : s.pc = offset base 5)
    (p28 : s.getReg .x28 = p) (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t, Run readerClob image s t 6 ∧ t.pc = offset base 11 ∧ BufferAt t (VerifyGamma.startBuffer p) := by
  have pre := traceRun (clob := [.x14, .x28])
    (symRun_reloc syBufferInit rfl (bodySub code 5 3 (by decide) (by decide)) s pc trivial) rfl rfl
  let u := traceState base 5 s syBufferInit.res
  have upc : u.pc = offset base 8 := relocate base 5 12#64
  have uptr : u.getReg .x14 = VERIFY_SEL_BASE + BitVec.ofNat 64 (p.toNat / 8) := by
    simp only [u, traceState, SymState.toState_getReg, syBufferInit.res, RegFile.get, E.eval, BinOp.eval,
      p28, hbase, show (3#64 : Word).toNat % 64 = 3 from rfl, shr3]
    exact BitVec.add_comm _ _
  have uoff : u.getReg .x28 = p &&& 7#64 := by
    simp only [u, traceState, SymState.toState_getReg, syBufferInit.res, RegFile.get, E.eval, BinOp.eval, p28]
  obtain ⟨v, ld, vpc, vbyte⟩ := loadBufferByte code 8 (p.toNat / 8) hp (by decide) rfl u upc uptr (pre.table tab)
  have post := traceRun (clob := [.x12])
    (symRun_reloc syBufferInitTail rfl (bodySub code 9 2 (by decide) (by decide)) v vpc trivial) rfl rfl
  let t := traceState base 9 v syBufferInitTail.res
  have off : v.getReg .x28 = p &&& 7#64 := (ld.regs .x28 (by decide)).trans uoff
  refine ⟨t, ((pre.mono (clob' := readerClob) (by decide)).trans (ld.mono (by decide))).trans (post.mono (by decide)),
    relocate base 9 8#64, (post.regs .x14 (by decide)).trans ((ld.regs .x14 (by decide)).trans uptr), ?_⟩
  simp only [t, traceState, SymState.toState_getReg, syBufferInitTail.res, RegFile.get, E.eval, BinOp.eval,
    off, vbyte, VerifyGamma.startBuffer, VerifyGamma.byteWithSentinel]

/-- The buffered decoder returns the checked selector rank with no memory writes. -/
theorem selectRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectVerifyCode.drop 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = offset base 2) (block : s.getReg .x7 = VERIFY_SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)))
    (pos : s.getReg .x28 = (VerifyGamma.gammaAnchor (k / 128)).pos) (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (hbase : s.getReg .x2 = VERIFY_SEL_BASE) (tab : VerifySelTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 + VerifyGamma.gammaMaxGapCycles ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨ip, out, spec, hout, cost⟩ := VerifyGamma.gammaLookup_spec k hk
  obtain ⟨u, uRun, upc, upos, urank, urem⟩ := anchorRun code k hk pc block idx pos tab
  have doReturn (v : MachineState) (n : Nat) (run : Run Clob image s v n)
      (vpc : v.pc = offset base 30) (vr : (v.getReg .x7).toNat = d180Sel k) (hn : n ≤ 3620) :
      ∃ t n, Steps image s n n t ∧ n ≤ 4 + VerifyGamma.gammaMaxGapCycles ∧
        t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
        RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    have hf : fetch image v = some (.base (.JALR .x0 .x5 0#12)) :=
      (bodyFetch code 30 (by decide) _ rfl v vpc).trans rfl
    let t := v.setPC (v.getReg .x5 &&& ~~~1#64)
    have st : Steps image v 1 1 t := Steps.step hf
      (by simp [t, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12])
      (Steps.refl _)
    have ht := run.trans ((Run.setPC (clob := Clob) st))
    exact ⟨t, n+1, ht.steps, by unfold VerifyGamma.gammaMaxGapCycles; omega,
      by change v.getReg .x5 &&& ~~~1#64 = _; rw [run.regs .x5 (by decide)],
      by simpa [t, MachineState.getReg_setPC] using vr, ht.regs, ht.mem⟩
  cases hrem : k % 128 with
  | zero =>
      have eq : VerifyGamma.anchorCursor (k / 128) = out := by simpa [VerifyGamma.gammaWalk, hrem] using spec
      rw [← eq] at hout
      exact doReturn u 3 uRun (by simpa [hrem] using upc) (by rw [urank]; exact hout) (by decide)
  | succ n =>
      obtain ⟨v, rv, vpc, vbuf⟩ := bufferInit code u _ ip (by simpa [hrem] using upc) upos
        ((uRun.regs .x2 (by decide)).trans hbase) (uRun.table tab)
      have pre := uRun.trans (widenRun rv (by decide))
      obtain ⟨w, n', wRun, wcost, wpc, wrank⟩ := walkRun code (n + 1) _ out v (by omega)
        (by simpa only [hrem] using spec) vpc vbuf
        ((rv.regs .x7 (by decide)).trans urank) ((rv.regs .x31 (by decide)).trans (by simpa [hrem] using urem))
        (pre.table tab)
      exact doReturn w _ (pre.trans wRun) wpc (by rw [wrank, hout]) (by unfold VerifyGamma.anchorCursor at wcost; dsimp at wcost; omega)

end ShrincsGolfCandidate.Bgs4.TV.Machine.GammaSelectVerify
