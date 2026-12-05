import ShrincsGolfCandidate.Bgs4.D180V9
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Machine proof of the V9 select routine

`v9SelectCode` runs as a block-by-block simulation of the model in `D180V9.lean`: each straight-line
block is executed symbolically (`shrincs_block`), the table loads (`lhu`, `lwu`) and the closing
`jalr` are stepped by hand, and the loops follow `v9Peek`, `v9Ez`, `v9Top` and `v9Walk`.
`selectRun` combines them with `v9Lookup_spec`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.V9Select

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

/-- The two anchor instructions in the caller's slots: `add t2, t2, sp; lhu t3, 1486(t2)`. -/
def anchorCode : List (BitVec 32) := [0x002383b3#32, 0x5ce3de03#32]

/-- Registers the routine may change (`t5` is listed for the callers' frame, it is not written). -/
def Clob : List Reg := [.x7, .x10, .x12, .x14, .x28, .x30, .x31]

/-- Registers the field loop may change. -/
private def PeekClob : List Reg := [.x10, .x12, .x14, .x28, .x31]

/-- Registers the skip reader may change. -/
private def TopClob : List Reg := [.x10, .x12, .x14, .x28]

private structure Run (clob : List Reg) (image : Image) (s t : MachineState) (n : Nat) : Prop where
  steps : Steps image s n n t
  regs : RegsPreserved clob s t
  mem : ∀ a, t.getMem a = s.getMem a

private theorem Run.refl (clob : List Reg) (image : Image) (s : MachineState) : Run clob image s s 0 :=
  ⟨Steps.refl s, RegsPreserved.refl _ _, fun _ => rfl⟩

private theorem Run.trans {clob : List Reg} {image : Image} {s t u : MachineState} {n m : Nat}
    (h : Run clob image s t n) (h' : Run clob image t u m) : Run clob image s u (n + m) :=
  ⟨h.steps.trans h'.steps, h.regs.trans h'.regs (fun _ x => x) (fun _ x => x),
    fun a => (h'.mem a).trans (h.mem a)⟩

private theorem Run.of_eq {clob : List Reg} {image : Image} {s t : MachineState} {n m : Nat}
    (h : Run clob image s t n) (heq : n = m) : Run clob image s t m := heq ▸ h

private theorem Run.mono {clob clob' : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    (h : Run clob image s t n) (hsub : ∀ r ∈ clob, r ∈ clob') : Run clob' image s t n :=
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

/-! ### Table access -/

private theorem tableAccess (i w : Nat) (hi : i < 1528) (hw : i + w ≤ 1528)
    (hal : (SEL_LO + i) % w = 0) : accessValid (SEL_BASE + BitVec.ofNat 64 i) w = true := by
  apply accessValid_of_nat
  · rw [sel_addr_toNat i hi]
    unfold SEL_LO MEMORY_BYTES at *
    omega
  · rwa [sel_addr_toNat i hi]

private theorem tableByte {s : MachineState} (h : SelTableAt s) (i : Nat) (hi : i < 1528) :
    s.getByte (SEL_BASE + BitVec.ofNat 64 i) = v9Byte i :=
  (h i hi).trans (v9Byte_eq i hi).symm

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

/-- A naturally aligned word is its four bytes in little-endian order. -/
theorem getWord32_toNat_bytes (s : MachineState) (a : Word) (ha : a.toNat % 4 = 0) :
    (s.getWord32 a).toNat = (s.getByte a).toNat + 256 * (s.getByte (a + 1#64)).toNat +
      65536 * (s.getByte (a + 2#64)).toNat + 16777216 * (s.getByte (a + 3#64)).toNat := by
  have hlt := a.isLt
  have hadd : ∀ i : Nat, i < 4 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hal : ∀ i : Nat, i < 4 → alignToDword (a + BitVec.ofNat 64 i) = alignToDword a := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, hadd i hi]
    omega
  have hbo : ∀ i : Nat, i < 4 → byteOffset (a + BitVec.ofNat 64 i) = byteOffset a + i := by
    intro i hi
    rw [byteOffset_eq, byteOffset_eq, hadd i hi]
    omega
  unfold MachineState.getWord32 MachineState.getByte
  rw [hal 1 (by decide), hal 2 (by decide), hal 3 (by decide), hbo 1 (by decide), hbo 2 (by decide),
    hbo 3 (by decide), byteOffset_eq]
  generalize s.getMem (alignToDword a) = w
  simp only [extractWord32, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb : a.toNat % 8 / 4 * 32 = a.toNat % 8 * 8 := by omega
  rw [hb, show (a.toNat % 8 + 1) * 8 = a.toNat % 8 * 8 + 8 by ring,
    show (a.toNat % 8 + 2) * 8 = a.toNat % 8 * 8 + 16 by ring,
    show (a.toNat % 8 + 3) * 8 = a.toNat % 8 * 8 + 24 by ring, pow_add, pow_add, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (a.toNat % 8 * 8) = x
  omega

private theorem tableHalfword {s : MachineState} (tab : SelTableAt s) (i : Nat)
    (hi : i + 2 ≤ 1528) (hal : i % 2 = 0) :
    (s.getHalfword (SEL_BASE + BitVec.ofNat 64 i)).zeroExtend 64 = BitVec.ofNat 64 (v9Half i) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_zeroExtend16_toNat,
    getHalfword_toNat_bytes s _ (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega),
    BitVec.add_assoc, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1,
    tableByte tab i (by omega), tableByte tab (i + 1) (by omega),
    bv_ofNat_toNat_of_lt (by unfold v9Half; omega)]
  unfold v9Byte v9Half
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 8 * (i + 1) = 8 * i + 8 by ring, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (d180V9Packed >>> (8 * i)) 8]
  generalize d180V9Packed >>> (8 * i) = x
  omega

private theorem zeroExtend32_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

private theorem tableWord {s : MachineState} (tab : SelTableAt s) (w : Nat) (hw : 4 * w + 4 ≤ 1528) :
    (s.getWord32 (SEL_BASE + BitVec.ofNat 64 (4 * w))).zeroExtend 64 = BitVec.ofNat 64 (v9Word w) := by
  apply BitVec.eq_of_toNat_eq
  rw [zeroExtend32_toNat,
    getWord32_toNat_bytes s _ (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega),
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 (4 * w) + 1#64 = BitVec.ofNat 64 (4 * w + 1) from bv_ofNat_add _ 1,
    show BitVec.ofNat 64 (4 * w) + 2#64 = BitVec.ofNat 64 (4 * w + 2) from bv_ofNat_add _ 2,
    show BitVec.ofNat 64 (4 * w) + 3#64 = BitVec.ofNat 64 (4 * w + 3) from bv_ofNat_add _ 3,
    tableByte tab _ (by omega), tableByte tab _ (by omega), tableByte tab _ (by omega),
    tableByte tab _ (by omega), bv_ofNat_toNat_of_lt (by unfold v9Word; omega)]
  unfold v9Byte v9Word
  simp only [BitVec.toNat_ofNat]
  rw [show 8 * (4 * w + 1) = 32 * w + 8 by ring, show 8 * (4 * w + 2) = 32 * w + 16 by ring,
    show 8 * (4 * w + 3) = 32 * w + 24 by ring, show 8 * (4 * w) = 32 * w by ring,
    Nat.shiftRight_add, Nat.shiftRight_add, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (d180V9Packed >>> (32 * w)) 8,
    Nat.shiftRight_eq_div_pow (d180V9Packed >>> (32 * w)) 16,
    Nat.shiftRight_eq_div_pow (d180V9Packed >>> (32 * w)) 24]
  generalize d180V9Packed >>> (32 * w) = x
  omega

/-! ### Code slices -/

private def frag (i n : Nat) : List (BitVec 32) := (v9SelectCode.drop i).take n

private theorem bodySub {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    (i len : Nat) (hlen : i + len ≤ 35) : CodeAt image (offset base i) (frag i len) :=
  CodeAt.sub code i len (by rw [show v9SelectCode.length = 35 from rfl]; exact hlen)

private theorem bodyFetch {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    (i : Nat) (w : BitVec 32) (hw : v9SelectCode[i]? = some w) (s : MachineState)
    (pc : s.pc = offset base i) : fetch image s = decodeInstruction w :=
  CodeAt.fetch_at code i w hw s pc

shrincs_block symEntry := symRun {} (frag 1 2) 0x1000#64 3
shrincs_block symPair := symRun {} (frag 3 1) 0x1000#64 2
shrincs_block symPeekAddr := symRun {} (frag 4 3) 0x1000#64 4
shrincs_block symPeekWin := symRun {} (frag 9 7) 0x1000#64 8
shrincs_block symZero := symRun {} (frag 16 3) 0x1000#64 4
shrincs_block symRunF := symRun {} (frag 19 3) 0x1000#64 4
shrincs_block symTop := symRun {} (frag 22 3) 0x1000#64 4
shrincs_block symEsc := symRun {} (frag 25 1) 0x1000#64 2
shrincs_block symEz := symRun {} (frag 26 4) 0x1000#64 5
shrincs_block symJTop := symRun {} (frag 30 1) 0x1000#64 2
shrincs_block symSkip := symRun {} (frag 31 3) 0x1000#64 4
shrincs_block symAnchorAddr := symRun {} (anchorCode.take 1) 0x1000#64 2

private theorem symRegs {clob : List Reg} {s : MachineState} {p : Word} {r : Result}
    (hr : regFilePreserved clob r.st.regs = true) :
    RegsPreserved clob s (r.st.toState s p) :=
  SymState.regsPreserved hr s p

/-! ### Blocks -/

private theorem word_mod512 (k : Nat) (hk : k < 5352) :
    BitVec.ofNat 64 k &&& 511#64 = BitVec.ofNat 64 (k % 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : k % 512 < 2 ^ 64)]
  change k &&& 511 = k % 512
  exact Nat.and_two_pow_sub_one_eq_mod k 9

/-- `SEL`: loads the anchor rank and keeps `j = k % 512` in `t6`. -/
private theorem entryRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (k : Nat) (hk : k < 5352) (pc : s.pc = offset base 0)
    (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 512)))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k) (tab : SelTableAt s) :
    ∃ t, Run Clob image s t 3 ∧ t.pc = offset base 3 ∧
      t.getReg .x7 = BitVec.ofNat 64 (v9Half (1484 + 4 * (k / 512))) + BitVec.ofNat 64 (k % 512) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k % 512) ∧ t.getReg .x28 = s.getReg .x28 := by
  let i := 1484 + 4 * (k / 512)
  have hi : i + 2 ≤ 1528 := by dsimp [i]; omega
  have addr0 : s.getReg .x7 + signExtend12 1484#12 = SEL_BASE + BitVec.ofNat 64 i := by
    rw [block, BitVec.add_assoc, show signExtend12 1484#12 = BitVec.ofNat 64 1484 from rfl, bv_ofNat_add,
      Nat.add_comm]
  have fetch0 : fetch image s = some (.base (.LHU .x7 .x7 1484#12)) := by
    rw [bodyFetch code 0 _ (by rfl) s pc]
    rfl
  have st1 := Steps.of_lhu fetch0 (by
    rw [addr0]
    exact tableAccess i 2 (by omega) (by omega) (by unfold SEL_LO; dsimp only [i]; omega))
  set s1 := (s.setReg .x7 ((s.getHalfword (s.getReg .x7 + signExtend12 1484#12)).zeroExtend 64)).setPC
    (s.pc + 4#64)
  have run1 : Run Clob image s s1 1 := Run.setReg st1 (by decide)
  have pc1 : s1.pc = offset base 1 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact offset_add base 0 1
  have rank1 : s1.getReg .x7 = BitVec.ofNat 64 (v9Half i) := by
    change ((s.setReg .x7 _).setPC _).getReg .x7 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr0,
      tableHalfword tab i hi (by dsimp [i]; omega)]
  have idx1 : s1.getReg .x31 = BitVec.ofNat 64 k := idx
  have pos1 : s1.getReg .x28 = s.getReg .x28 := rfl
  have sub1 : CodeAt image (offset base 1) (frag 1 2) := bodySub code 1 2 (by decide)
  have st2 := symRun_reloc symEntry rfl sub1 s1 pc1 trivial
  set s2 := symEntry.res.st.toState s1 (symEntry.res.pc.eval s1 + (offset base 1 - 0x1000#64))
  have run2 : Run Clob image s1 s2 2 :=
    ⟨st2, symRegs (r := symEntry.res) rfl, SymState.memEq_of_nil (st := symEntry.res.st) rfl s1 _⟩
  refine ⟨s2, run1.trans run2, relocate base 1 8#64, ?_, ?_, ?_⟩
  · simp only [s2, SymState.toState_getReg, symEntry.res, RegFile.get, E.eval, BinOp.eval, rank1, idx1,
      word_mod512 k hk]
    rfl
  · simp only [s2, SymState.toState_getReg, symEntry.res, RegFile.get, E.eval, BinOp.eval, idx1,
      word_mod512 k hk]
  · exact (SymState.regsPreserved (st := symEntry.res.st) (clob := [.x7, .x31]) rfl s1 _ .x28 (by decide)).trans
      pos1

/-- `PAIR`: `a4 = 3`. -/
private theorem pairRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 3) :
    ∃ t, Run [.x14] image s t 1 ∧ t.pc = offset base 4 ∧ t.getReg .x14 = 3#64 := by
  have sub : CodeAt image (offset base 3) (frag 3 1) := bodySub code 3 1 (by decide)
  have st := symRun_reloc symPair rfl sub s pc trivial
  refine ⟨_, ⟨st, symRegs (r := symPair.res) rfl, SymState.memEq_of_nil (st := symPair.res.st) rfl s _⟩,
    relocate base 3 4#64, ?_⟩
  simp only [SymState.toState_getReg, symPair.res, RegFile.get, E.eval]

private theorem winAddr (p : Word) (hp : p.toNat < 12192) :
    p >>> ((5#64 : Word).toNat % 64) <<< ((2#64 : Word).toNat % 64) + SEL_BASE =
      SEL_BASE + BitVec.ofNat 64 (4 * (p.toNat / 32)) := by
  rw [BitVec.add_comm, show (5#64 : Word).toNat % 64 = 5 from rfl, show (2#64 : Word).toNat % 64 = 2 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

/-- One `PEEK`: the window at `t3 = p`, its top field and `t3 + 2`. -/
private theorem peekStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} {p : Word} (pc : s.pc = offset base 4) (pos : s.getReg .x28 = p)
    (hp : p.toNat < 12192) (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Run [.x10, .x12, .x28] image s t 12 ∧
      t.pc = (if v9Win p >>> 62 = 0#64 then offset base 16 else offset base 19) ∧
      t.getReg .x28 = p + 2#64 ∧ t.getReg .x10 = v9Win p ∧ t.getReg .x12 = v9Win p >>> 62 := by
  let w := p.toNat / 32
  have hw : 4 * (w + 1) + 4 ≤ 1528 := by dsimp [w]; omega
  have subA : CodeAt image (offset base 4) (frag 4 3) := bodySub code 4 3 (by decide)
  have st1 := symRun_reloc symPeekAddr rfl subA s pc trivial
  set s1 := symPeekAddr.res.st.toState s (symPeekAddr.res.pc.eval s + (offset base 4 - 0x1000#64))
  have run1 : Run [.x10, .x12, .x28] image s s1 3 :=
    ⟨st1, symRegs (r := symPeekAddr.res) rfl, SymState.memEq_of_nil (st := symPeekAddr.res.st) rfl s _⟩
  have pc1 : s1.pc = offset base 7 := relocate base 4 12#64
  have addr1 : s1.getReg .x12 = SEL_BASE + BitVec.ofNat 64 (4 * w) := by
    simp only [s1, SymState.toState_getReg, symPeekAddr.res, RegFile.get, E.eval, BinOp.eval, pos, hbase]
    exact winAddr p hp
  have pos1 : s1.getReg .x28 = p :=
    (SymState.regsPreserved (st := symPeekAddr.res.st) (clob := [.x12]) rfl s _ .x28 (by decide)).trans pos
  have fetch2 : fetch image s1 = some (.base (.LWU .x10 .x12 0#12)) := by
    rw [bodyFetch code 7 _ (by rfl) s1 pc1]
    rfl
  have addr2 : s1.getReg .x12 + signExtend12 0#12 = SEL_BASE + BitVec.ofNat 64 (4 * w) := by
    change s1.getReg .x12 + 0#64 = _
    rw [BitVec.add_zero, addr1]
  have st2 := Steps.of_lwu fetch2 (by
    rw [addr2]
    exact tableAccess _ 4 (by omega) (by omega) (by unfold SEL_LO; omega))
  set s2 := (s1.setReg .x10 ((s1.getWord32 (s1.getReg .x12 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s1.pc + 4#64)
  have run2 : Run [.x10, .x12, .x28] image s s2 4 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 8 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 7 1
  have word2 : s2.getReg .x10 = BitVec.ofNat 64 (v9Word w) := by
    change ((s1.setReg .x10 _).setPC _).getReg .x10 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr2,
      tableWord (run1.table tab) w (by omega)]
  have addr2' : s2.getReg .x12 = SEL_BASE + BitVec.ofNat 64 (4 * w) := addr1
  have pos2 : s2.getReg .x28 = p := pos1
  have fetch3 : fetch image s2 = some (.base (.LWU .x12 .x12 4#12)) := by
    rw [bodyFetch code 8 _ (by rfl) s2 pc2]
    rfl
  have addr3 : s2.getReg .x12 + signExtend12 4#12 = SEL_BASE + BitVec.ofNat 64 (4 * (w + 1)) := by
    rw [addr2', BitVec.add_assoc, show signExtend12 4#12 = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 4 * w + 4 = 4 * (w + 1) by ring]
  have st3 := Steps.of_lwu fetch3 (by
    rw [addr3]
    exact tableAccess _ 4 (by omega) (by omega) (by unfold SEL_LO; omega))
  set s3 := (s2.setReg .x12 ((s2.getWord32 (s2.getReg .x12 + signExtend12 4#12)).zeroExtend 64)).setPC
    (s2.pc + 4#64)
  have run3 : Run [.x10, .x12, .x28] image s s3 5 := run2.trans (Run.setReg st3 (by decide))
  have pc3 : s3.pc = offset base 9 := by
    change s2.pc + 4#64 = _
    rw [pc2]
    exact offset_add base 8 1
  have word3 : s3.getReg .x12 = BitVec.ofNat 64 (v9Word (w + 1)) := by
    change ((s2.setReg .x12 _).setPC _).getReg .x12 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr3,
      tableWord (run2.table tab) (w + 1) (by omega)]
  have word3' : s3.getReg .x10 = BitVec.ofNat 64 (v9Word w) := word2
  have pos3 : s3.getReg .x28 = p := pos2
  have subW : CodeAt image (offset base 9) (frag 9 7) := bodySub code 9 7 (by decide)
  have st4 := symRun_reloc symPeekWin rfl subW s3 pc3 trivial
  set s4 := symPeekWin.res.st.toState s3 (symPeekWin.res.pc.eval s3 + (offset base 9 - 0x1000#64))
  have run4 : Run [.x10, .x12, .x28] image s s4 12 := run3.trans
    ⟨st4, symRegs (r := symPeekWin.res) rfl, SymState.memEq_of_nil (st := symPeekWin.res.st) rfl s3 _⟩
  have win4 : s4.getReg .x10 = v9Win p := by
    simp only [s4, SymState.toState_getReg, symPeekWin.res, RegFile.get, E.eval, BinOp.eval, word3, word3',
      pos3, show (32#64 : Word).toNat % 64 = 32 from rfl]
    rfl
  refine ⟨s4, run4, ?_, ?_, win4, ?_⟩
  · simp only [s4, SymState.toState_pc, symPeekWin.res, E.eval, BinOp.eval, CmpOp.eval, word3, word3', pos3,
      show (32#64 : Word).toNat % 64 = 32 from rfl, show (62#64 : Word).toNat % 64 = 62 from rfl]
    change (if (v9Win p >>> 62 != 0#64) = true then 4136#64 else 4124#64) + (offset base 9 - 0x1000#64) = _
    by_cases hz : v9Win p >>> 62 = 0#64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 9 28#64
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte]
      exact relocate base 9 40#64
  · simp only [s4, SymState.toState_getReg, symPeekWin.res, RegFile.get, E.eval, BinOp.eval, pos3]
  · simp only [s4, SymState.toState_getReg, symPeekWin.res, RegFile.get, E.eval, BinOp.eval, word3, word3',
      pos3, show (32#64 : Word).toNat % 64 = 32 from rfl, show (62#64 : Word).toNat % 64 = 62 from rfl]
    rfl

private theorem t6_step (t6 : Word) (z : Nat) :
    (t6 + 0xfffffffffffffffd#64) - BitVec.ofNat 64 (3 * z) = t6 - BitVec.ofNat 64 (3 * (z + 1)) := by
  rw [show (0xfffffffffffffffd#64 : Word) = -3#64 from rfl, BitVec.add_neg_eq_sub, BitVec.sub_sub,
    show 3 * (z + 1) = 3 + 3 * z by ring, BitVec.ofNat_add]

/-- The field loop from `PEEK` to `RUN`. -/
private theorem peekRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode) :
    ∀ (fuel : Nat) {s : MachineState} {p a t6 : Word} {k : V9Peek},
      v9Peek fuel p a = some k → s.pc = offset base 4 → s.getReg .x28 = p → s.getReg .x14 = a →
      s.getReg .x31 = t6 → s.getReg .x2 = SEL_BASE → SelTableAt s →
      ∃ t, Run PeekClob image s t k.cost ∧ t.pc = offset base 19 ∧ t.getReg .x28 = k.pos ∧
        t.getReg .x10 = k.win ∧ t.getReg .x12 = k.field ∧ t.getReg .x14 = k.width ∧
        t.getReg .x31 = t6 - BitVec.ofNat 64 (3 * k.zeros) := by
  intro fuel
  induction fuel with
  | zero => intro s p a t6 k h; simp [v9Peek] at h
  | succ fuel ih =>
    intro s p a t6 k h pc pos wid cnt hbase tab
    rw [v9Peek] at h
    split at h
    · rename_i hp
      obtain ⟨u, run, upc, upos, uwin, ufield⟩ := peekStep code pc pos hp hbase tab
      have uwid : u.getReg .x14 = a := (run.regs .x14 (by decide)).trans wid
      have ucnt : u.getReg .x31 = t6 := (run.regs .x31 (by decide)).trans cnt
      have run' : Run PeekClob image s u 12 := run.mono (by decide)
      by_cases hz : v9Win p >>> 62 = 0#64
      · rw [if_pos hz, Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        rw [if_pos hz] at upc
        have subZ : CodeAt image (offset base 16) (frag 16 3) := bodySub code 16 3 (by decide)
        have stZ := symRun_reloc symZero rfl subZ u upc trivial
        set v := symZero.res.st.toState u (symZero.res.pc.eval u + (offset base 16 - 0x1000#64))
        have runZ : Run PeekClob image u v 3 :=
          ⟨stZ, symRegs (r := symZero.res) rfl, SymState.memEq_of_nil (st := symZero.res.st) rfl u _⟩
        have vpc : v.pc = offset base 4 := relocate base 16 0xffffffffffffffd0#64
        have vpos : v.getReg .x28 = p + 2#64 :=
          (SymState.regsPreserved (st := symZero.res.st) (clob := [.x14, .x31]) rfl u _ .x28 (by decide)).trans upos
        have vwid : v.getReg .x14 = 2#64 := by
          simp only [v, SymState.toState_getReg, symZero.res, RegFile.get, E.eval]
        have vcnt : v.getReg .x31 = t6 + 0xfffffffffffffffd#64 := by
          simp only [v, SymState.toState_getReg, symZero.res, RegFile.get, E.eval, BinOp.eval, ucnt]
        have vbase : v.getReg .x2 = SEL_BASE := ((run'.trans runZ).regs .x2 (by decide)).trans hbase
        obtain ⟨t, runT, tpc, tpos, twin, tfield, twid, tcnt⟩ :=
          ih hk' vpc vpos vwid vcnt vbase ((run'.trans runZ).table tab)
        refine ⟨t, ((run'.trans runZ).trans runT).of_eq (by dsimp only), tpc, tpos, twin, tfield, twid, ?_⟩
        rw [tcnt, t6_step]
      · rw [if_neg hz, Option.some.injEq] at h
        subst h
        rw [if_neg hz] at upc
        refine ⟨u, run', upc, upos, uwin, ufield, uwid, ?_⟩
        rw [ucnt]
        simp
    · simp at h

/-- `RUN`: consume the window's field, subtract the run, leave when `t6` turns negative. -/
private theorem runStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 19) :
    ∃ t, Run [.x10, .x31] image s t 3 ∧
      t.pc = (if BitVec.slt (s.getReg .x31 - s.getReg .x12) 0#64 then offset base 34 else offset base 22) ∧
      t.getReg .x10 = s.getReg .x10 <<< 2 ∧ t.getReg .x31 = s.getReg .x31 - s.getReg .x12 := by
  have sub : CodeAt image (offset base 19) (frag 19 3) := bodySub code 19 3 (by decide)
  have st := symRun_reloc symRunF rfl sub s pc trivial
  refine ⟨_, ⟨st, symRegs (r := symRunF.res) rfl, SymState.memEq_of_nil (st := symRunF.res.st) rfl s _⟩,
    ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, symRunF.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases hz : BitVec.slt (s.getReg .x31 - s.getReg .x12) 0#64
    · simp only [hz, ↓reduceIte]
      exact relocate base 19 60#64
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 19 12#64
  · simp only [SymState.toState_getReg, symRunF.res, RegFile.get, E.eval, BinOp.eval,
      show (2#64 : Word).toNat % 64 = 2 from rfl]
  · simp only [SymState.toState_getReg, symRunF.res, RegFile.get, E.eval, BinOp.eval]

/-- `TOP`: read the skip field of width `a4`. -/
private theorem topStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 22) :
    ∃ t, Run [.x12] image s t 3 ∧
      t.pc = (if s.getReg .x10 >>> ((0#64 - s.getReg .x14).toNat % 64) = 0#64 then offset base 25
        else offset base 31) ∧
      t.getReg .x12 = s.getReg .x10 >>> ((0#64 - s.getReg .x14).toNat % 64) := by
  have sub : CodeAt image (offset base 22) (frag 22 3) := bodySub code 22 3 (by decide)
  have st := symRun_reloc symTop rfl sub s pc trivial
  refine ⟨_, ⟨st, symRegs (r := symTop.res) rfl, SymState.memEq_of_nil (st := symTop.res.st) rfl s _⟩,
    ?_, ?_⟩
  · simp only [SymState.toState_pc, symTop.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases hz : s.getReg .x10 >>> ((0#64 - s.getReg .x14).toNat % 64) = 0#64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 22 12#64
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte]
      exact relocate base 22 36#64
  · simp only [SymState.toState_getReg, symTop.res, RegFile.get, E.eval, BinOp.eval]

/-- The escape: `a4 = 1`. -/
private theorem escStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 25) :
    ∃ t, Run [.x14] image s t 1 ∧ t.pc = offset base 26 ∧ t.getReg .x14 = 1#64 := by
  have sub : CodeAt image (offset base 25) (frag 25 1) := bodySub code 25 1 (by decide)
  have st := symRun_reloc symEsc rfl sub s pc trivial
  refine ⟨_, ⟨st, symRegs (r := symEsc.res) rfl, SymState.memEq_of_nil (st := symEsc.res.st) rfl s _⟩,
    relocate base 25 4#64, ?_⟩
  simp only [SymState.toState_getReg, symEsc.res, RegFile.get, E.eval]

/-- `j TOP`. -/
private theorem jtopStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 30) :
    ∃ t, Run [] image s t 1 ∧ t.pc = offset base 22 := by
  have sub : CodeAt image (offset base 30) (frag 30 1) := bodySub code 30 1 (by decide)
  have st := symRun_reloc symJTop rfl sub s pc trivial
  exact ⟨_, ⟨st, symRegs (r := symJTop.res) rfl, SymState.memEq_of_nil (st := symJTop.res.st) rfl s _⟩,
    relocate base 30 0xffffffffffffffe0#64⟩

/-- The leading-zero loop `EZ`. -/
private theorem ezRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode) :
    ∀ (fuel : Nat) {s : MachineState} {v a p : Word} {e : V9Ez},
      v9Ez fuel v a p = some e → s.pc = offset base 26 → s.getReg .x10 = v → s.getReg .x14 = a →
      s.getReg .x28 = p →
      ∃ t, Run TopClob image s t e.cost ∧ t.pc = offset base 30 ∧ t.getReg .x10 = e.win ∧
        t.getReg .x14 = e.width ∧ t.getReg .x28 = e.pos := by
  intro fuel
  induction fuel with
  | zero => intro s v a p e h; simp [v9Ez] at h
  | succ fuel ih =>
    intro s v a p e h pc win wid pos
    have sub : CodeAt image (offset base 26) (frag 26 4) := bodySub code 26 4 (by decide)
    have st := symRun_reloc symEz rfl sub s pc trivial
    set u := symEz.res.st.toState s (symEz.res.pc.eval s + (offset base 26 - 0x1000#64))
    have run : Run TopClob image s u 4 :=
      ⟨st, symRegs (r := symEz.res) rfl, SymState.memEq_of_nil (st := symEz.res.st) rfl s _⟩
    have uwin : u.getReg .x10 = v <<< 1 := by
      simp only [u, SymState.toState_getReg, symEz.res, RegFile.get, E.eval, BinOp.eval, win,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
    have uwid : u.getReg .x14 = a + 1#64 := by
      simp only [u, SymState.toState_getReg, symEz.res, RegFile.get, E.eval, BinOp.eval, wid]
    have upos : u.getReg .x28 = p + 1#64 := by
      simp only [u, SymState.toState_getReg, symEz.res, RegFile.get, E.eval, BinOp.eval, pos]
    have upc : u.pc = (if BitVec.slt (v <<< 1) 0#64 then offset base 30 else offset base 26) := by
      simp only [u, SymState.toState_pc, symEz.res, E.eval, BinOp.eval, CmpOp.eval, win,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      by_cases hz : BitVec.slt (v <<< 1) 0#64
      · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact relocate base 26 16#64
      · simp only [hz, Bool.not_false, ↓reduceIte]
        exact relocate base 26 0#64
    rw [v9Ez] at h
    by_cases hz : BitVec.slt (v <<< 1) 0#64
    · rw [if_pos hz, Option.some.injEq] at h
      subst h
      rw [if_pos hz] at upc
      exact ⟨u, run, upc, uwin, uwid, upos⟩
    · rw [if_neg hz, Option.map_eq_some_iff] at h
      obtain ⟨e', he', rfl⟩ := h
      rw [if_neg hz] at upc
      obtain ⟨t, runT, tpc, twin, twid, tpos⟩ := ih he' upc uwin uwid upos
      exact ⟨t, (run.trans runT).of_eq rfl, tpc, twin, twid, tpos⟩

/-- The skip reader from `TOP` to `SKIPF`. -/
private theorem topRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode) :
    ∀ (fuel : Nat) {s : MachineState} {v a p : Word} {r : V9Top},
      v9Top fuel v a p = some r → s.pc = offset base 22 → s.getReg .x10 = v → s.getReg .x14 = a →
      s.getReg .x28 = p →
      ∃ t, Run TopClob image s t r.cost ∧ t.pc = offset base 31 ∧ t.getReg .x12 = r.skip ∧
        t.getReg .x14 = r.width ∧ t.getReg .x28 = r.pos := by
  intro fuel
  induction fuel with
  | zero => intro s v a p r h; simp [v9Top] at h
  | succ fuel ih =>
    intro s v a p r h pc win wid pos
    obtain ⟨u, run, upc, uskip⟩ := topStep code pc
    have run' : Run TopClob image s u 3 := run.mono (by decide)
    rw [win, wid] at upc uskip
    have uwin : u.getReg .x10 = v := (run.regs .x10 (by decide)).trans win
    have uwid : u.getReg .x14 = a := (run.regs .x14 (by decide)).trans wid
    have upos : u.getReg .x28 = p := (run.regs .x28 (by decide)).trans pos
    rw [v9Top] at h
    by_cases hz : v >>> ((0#64 - a).toNat % 64) = 0#64
    · rw [if_pos hz] at h upc
      cases he : v9Ez 16 v 1#64 p with
      | none => rw [he] at h; simp at h
      | some e =>
        rw [he, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', rfl⟩ := h
        obtain ⟨u1, run1, pc1, wid1⟩ := escStep code upc
        obtain ⟨u2, run2, pc2, win2, wid2, pos2⟩ := ezRun code 16 he pc1
          ((run1.regs .x10 (by decide)).trans uwin) wid1 ((run1.regs .x28 (by decide)).trans upos)
        obtain ⟨u3, run3, pc3⟩ := jtopStep code pc2
        obtain ⟨t, runT, tpc, tskip, twid, tpos⟩ := ih hr' pc3
          ((run3.regs .x10 (by decide)).trans win2) ((run3.regs .x14 (by decide)).trans wid2)
          ((run3.regs .x28 (by decide)).trans pos2)
        refine ⟨t, ((((run'.trans (run1.mono (by decide))).trans run2).trans (run3.mono (by decide))).trans
          runT).of_eq (by dsimp only), tpc, tskip, twid, tpos⟩
    · rw [if_neg hz, Option.some.injEq] at h
      subst h
      rw [if_neg hz] at upc
      exact ⟨u, run', upc, uskip, uwid, upos⟩

/-- `SKIPF`: advance `t3` past the field, add the skip to `t2`, back to `PAIR`. -/
private theorem skipStep {image : Image} {base : Word} (code : CodeAt image base v9SelectCode)
    {s : MachineState} (pc : s.pc = offset base 31) :
    ∃ t, Run [.x7, .x28] image s t 3 ∧ t.pc = offset base 3 ∧
      t.getReg .x28 = s.getReg .x28 + s.getReg .x14 ∧ t.getReg .x7 = s.getReg .x7 + s.getReg .x12 := by
  have sub : CodeAt image (offset base 31) (frag 31 3) := bodySub code 31 3 (by decide)
  have st := symRun_reloc symSkip rfl sub s pc trivial
  refine ⟨_, ⟨st, symRegs (r := symSkip.res) rfl, SymState.memEq_of_nil (st := symSkip.res.st) rfl s _⟩,
    relocate base 31 0xffffffffffffff90#64, ?_, ?_⟩
  · simp only [SymState.toState_getReg, symSkip.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, symSkip.res, RegFile.get, E.eval, BinOp.eval]

/-- The walk from `PAIR` to the `DONE` branch, following `v9Walk`. -/
private theorem walkRun {image : Image} {base : Word} (code : CodeAt image base v9SelectCode) :
    ∀ (fuel : Nat) {s : MachineState} {t2 t6 p r : Word} {c : Nat},
      v9Walk fuel t2 t6 p = some (r, c) → s.pc = offset base 3 → s.getReg .x7 = t2 →
      s.getReg .x31 = t6 → s.getReg .x28 = p → s.getReg .x2 = SEL_BASE → SelTableAt s →
      ∃ t, Run Clob image s t c ∧ t.pc = offset base 34 ∧ t.getReg .x7 = r := by
  intro fuel
  induction fuel with
  | zero => intro s t2 t6 p r c h; simp [v9Walk] at h
  | succ fuel ih =>
    intro s t2 t6 p r c h pc h7 h31 h28 hbase tab
    rw [v9Walk] at h
    cases hk : v9Peek 16 p 3#64 with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      simp only at h
      obtain ⟨u1, run1, pc1, wid1⟩ := pairRun code pc
      obtain ⟨u2, run2, pc2, pos2, win2, field2, wid2, cnt2⟩ := peekRun code 16 hk pc1
        ((run1.regs .x28 (by decide)).trans h28) wid1 ((run1.regs .x31 (by decide)).trans h31)
        ((run1.regs .x2 (by decide)).trans hbase) (run1.table tab)
      obtain ⟨u3, run3, pc3, win3, cnt3⟩ := runStep code pc2
      rw [cnt2, field2] at pc3 cnt3
      rw [win2] at win3
      have run13 : Run Clob image s u3 (1 + k.cost + 3) :=
        ((run1.mono (by decide)).trans (run2.mono (by decide))).trans (run3.mono (by decide))
      have r7 : u3.getReg .x7 = t2 := (run3.regs .x7 (by decide)).trans
        ((run2.regs .x7 (by decide)).trans ((run1.regs .x7 (by decide)).trans h7))
      by_cases hz : BitVec.slt (t6 - BitVec.ofNat 64 (3 * k.zeros) - k.field) 0#64
      · rw [if_pos hz, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [if_pos hz] at pc3
        exact ⟨u3, run13.of_eq (by omega), pc3, r7⟩
      · rw [if_neg hz] at h pc3
        cases ht : v9Top 2 (k.win <<< 2) k.width k.pos with
        | none => rw [ht] at h; simp at h
        | some tt =>
          rw [ht] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨r', c'⟩, hr', heq⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨u4, run4, pc4, skip4, wid4, pos4⟩ := topRun code 2 ht pc3 win3
            ((run3.regs .x14 (by decide)).trans wid2) ((run3.regs .x28 (by decide)).trans pos2)
          obtain ⟨u5, run5, pc5, pos5, r75⟩ := skipStep code pc4
          have run15 : Run Clob image s u5 (1 + k.cost + 3 + tt.cost + 3) :=
            (run13.trans (run4.mono (by decide))).trans (run5.mono (by decide))
          have r4 : u4.getReg .x7 = t2 := (run4.regs .x7 (by decide)).trans r7
          obtain ⟨t, runT, tpc, tr⟩ := ih hr' pc5 (by rw [r75, r4, skip4]) (by
              rw [run5.regs .x31 (by decide), run4.regs .x31 (by decide), cnt3])
            (by rw [pos5, pos4, wid4]) ((run15.regs .x2 (by decide)).trans hbase) (run15.table tab)
          exact ⟨t, (run15.trans runT).of_eq (by omega), tpc, tr⟩

/-- The anchor instructions in the caller: `t2 = sp + 4 * (k / 512)`, `t3` = the anchor's bit position. -/
theorem prepareAnchor {image : Image} {base : Word}
    (code : CodeAt image base anchorCode) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = base) (block : s.getReg .x7 = BitVec.ofNat 64 (4 * (k / 512)))
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = offset base 2 ∧
      t.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 512)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (v9Half (1486 + 4 * (k / 512))) ∧
      RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let i := 4 * (k / 512)
  have subA : CodeAt image (offset base 0) (anchorCode.take 1) := CodeAt.sub code 0 1 (by decide)
  have st1 := symRun_reloc symAnchorAddr rfl subA s (by simpa [offset] using pc) trivial
  set s1 := symAnchorAddr.res.st.toState s (symAnchorAddr.res.pc.eval s + (offset base 0 - 0x1000#64))
  have run1' : Run [.x7] image s s1 1 :=
    ⟨st1, symRegs (r := symAnchorAddr.res) rfl, SymState.memEq_of_nil (st := symAnchorAddr.res.st) rfl s _⟩
  have run1 : Run [.x7, .x28] image s s1 1 := run1'.mono (by decide)
  have pc1 : s1.pc = offset base 1 := relocate base 0 4#64
  have addr1 : s1.getReg .x7 = SEL_BASE + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, symAnchorAddr.res, RegFile.get, E.eval, BinOp.eval, block, hbase]
    exact BitVec.add_comm _ _
  have addr1' : s1.getReg .x7 + signExtend12 1486#12 = SEL_BASE + BitVec.ofNat 64 (1486 + i) := by
    rw [addr1, BitVec.add_assoc, show signExtend12 1486#12 = BitVec.ofNat 64 1486 from rfl, bv_ofNat_add,
      Nat.add_comm]
  have fetch1 : fetch image s1 = some (.base (.LHU .x28 .x7 1486#12)) := by
    rw [CodeAt.fetch_at code 1 _ (by rfl) s1 pc1]
    rfl
  have hi : i ≤ 40 := by dsimp [i]; omega
  have st2 := Steps.of_lhu fetch1 (by
    rw [addr1']
    exact tableAccess (1486 + i) 2 (by omega) (by omega) (by unfold SEL_LO; dsimp only [i]; omega))
  set s2 := (s1.setReg .x28 ((s1.getHalfword (s1.getReg .x7 + signExtend12 1486#12)).zeroExtend 64)).setPC
    (s1.pc + 4#64)
  have run2 : Run [.x7, .x28] image s s2 2 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 1 1
  have pos2 : s2.getReg .x28 = BitVec.ofNat 64 (v9Half (1486 + i)) := by
    change ((s1.setReg .x28 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1',
      tableHalfword (run1.table tab) _ (by omega) (by dsimp [i]; omega)]
  exact ⟨s2, run2.steps, pc2, addr1, pos2, run2.regs, run2.mem⟩

/-- **The V9 select routine.** Entered at `base` with `t2 = sp + 4 * (k / 512)`, `t3` = the anchor's bit
    position and `t6 = k`, it returns through `t0` with `t2 = d180Sel k`, within `4 + v9MaxWalkCycles`
    steps, changing only `Clob` and no memory. -/
theorem selectRun {image : Image} {base : Word}
    (code : CodeAt image base v9SelectCode) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = base) (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 512)))
    (pos : s.getReg .x28 = BitVec.ofNat 64 (v9Half (1486 + 4 * (k / 512))))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 + v9MaxWalkCycles ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u1, run1, pc1, rank1, cnt1, pos1⟩ :=
    entryRun code k hk (by simpa [offset] using pc) block idx tab
  obtain ⟨r, c, walk, hr, hc⟩ := v9Lookup_spec k hk
  obtain ⟨u, run2, pcu, ranku⟩ := walkRun code 256 walk pc1 rank1 cnt1 (pos1.trans pos)
    ((run1.regs .x2 (by decide)).trans hbase) (run1.table tab)
  have hu : fetch image u = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [bodyFetch code 34 _ (by rfl) u pcu]
    rfl
  have stepRet : Steps image u 1 1 (u.setPC (u.getReg .x5 &&& ~~~1#64)) := by
    refine Steps.step hu ?_ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have total := (run1.trans run2).trans (Run.setPC (clob := Clob) stepRet)
  refine ⟨_, _, total.steps, by omega, ?_, ?_, total.regs, total.mem⟩
  · change u.getReg .x5 &&& ~~~1#64 = _
    rw [run2.regs .x5 (by decide), run1.regs .x5 (by decide)]
  · simpa only [MachineState.getReg_setPC, ranku] using hr

end ShrincsGolfCandidate.Bgs4.Machine.V9Select
