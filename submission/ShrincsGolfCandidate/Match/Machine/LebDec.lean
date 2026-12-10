import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# Generic relocatable 14-instruction LEB+backref decoder (`CODE_leb_loop`)

One single proof serves all three images (`kgData` 88 words in keygen, and `roLeb` 160 words in
both verify and sign). Each output word is either a big-endian 7-bit signed-terminated literal or
a 1-byte backward copy (`d ∈ 1 .. 65` words back).
-/

namespace ShrincsGolfCandidate.S2769.Machine.LebDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Stream byte `j` as `lb` sign-extends it. -/
def sbyte (stream : List Byte) (j : Nat) : Word := (stream.getD j 0#8).signExtend 64

/-- One `slli 7 / add` byte accumulation step. -/
def accStep (stream : List Byte) (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte stream j

/-- Fold `n` stream bytes starting at `j`. -/
def accFrom (stream : List Byte) (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom stream (accStep stream acc j) (j + 1) n

/-- Accumulator value after reading word `d`'s bytes. -/
def dwAcc (stream : List Byte) (offs : List Nat) (d : Nat) : Word :=
  accFrom stream 0#64 (offs.getD d 0) (offs.getD (d + 1) 0 - offs.getD d 0)

/-- Per-word stream validity predicate (decidable via `decide +kernel`). -/
abbrev DwOk (dstBase : Nat) (stream : List Byte) (offs dists : List Nat) (target : Nat → Word) (d : Nat) : Prop :=
  let o0 := offs.getD d 0
  let o1 := offs.getD (d + 1) 0
  let dist := dists.getD d 0
  o0 < o1 ∧ o1 ≤ stream.length ∧
  (∀ j ∈ List.range' o0 (o1 - o0 - 1), BitVec.slt (sbyte stream j) 0#64 = false) ∧
  BitVec.slt (sbyte stream (o1 - 1)) 0#64 = true ∧
  (if dist = 0 then
    BitVec.ult (dwAcc stream offs d + 63#64) (sbyte stream (o1 - 1)) = true ∧
    dwAcc stream offs d + 63#64 = target d
  else
    BitVec.ult (dwAcc stream offs d + 63#64) (sbyte stream (o1 - 1)) = false ∧
    dist ≤ d ∧
    ((dwAcc stream offs d + 63#64) <<< 3) + BitVec.ofNat 64 (dstBase + 8 * d) =
      BitVec.ofNat 64 (dstBase + 8 * (d - dist)) ∧
    target (d - dist) = target d)

/-- Exact step count for word `d`. -/
def dwSteps (offs dists : List Nat) (d : Nat) : Nat :=
  6 + 5 * (offs.getD (d + 1) 0 - offs.getD d 0) + (if dists.getD d 0 = 0 then 0 else 3)

/-- Total step count for words `d .. d + n - 1`. -/
def dwStepsFrom (offs dists : List Nat) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps offs dists d + dwStepsFrom offs dists (d + 1) n

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private def lbBlk0  : List (BitVec 32) := (CODE_leb_loop.drop 0).take 1
private def lbBlk2  : List (BitVec 32) := (CODE_leb_loop.drop 2).take 4
private def lbBlk6  : List (BitVec 32) := (CODE_leb_loop.drop 6).take 2
private def lbBlk8  : List (BitVec 32) := (CODE_leb_loop.drop 8).take 2
private def lbBlk11 : List (BitVec 32) := (CODE_leb_loop.drop 11).take 3

shrincs_block lbSym0  := symRun {} lbBlk0  0x1000#64 2
shrincs_block lbSym2  := symRun {} lbBlk2  0x1000#64 5
shrincs_block lbSym6  := symRun {} lbBlk6  0x1000#64 3
shrincs_block lbSym8  := symRun {} lbBlk8  0x1000#64 3
shrincs_block lbSym11 := symRun {} lbBlk11 0x1000#64 4

private theorem lbIndep0  : allPcIndep lbBlk0  = true := rfl
private theorem lbIndep2  : allPcIndep lbBlk2  = true := rfl
private theorem lbIndep6  : allPcIndep lbBlk6  = true := rfl
private theorem lbIndep8  : allPcIndep lbBlk8  = true := rfl
private theorem lbIndep11 : allPcIndep lbBlk11 = true := rfl

private theorem lbPres0  : regFilePreserved [.x28] lbSym0.res.st.regs = true := rfl
private theorem lbPres2  : regFilePreserved [.x2, .x28] lbSym2.res.st.regs = true := rfl
private theorem lbPres6  : regFilePreserved [.x28] lbSym6.res.st.regs = true := rfl
private theorem lbPres8  : regFilePreserved [.x29] lbSym8.res.st.regs = true := rfl
private theorem lbPres11 : regFilePreserved [.x6] lbSym11.res.st.regs = true := rfl

private theorem lbMemNil0 : lbSym0.res.st.mem = [] := rfl
private theorem lbMemNil2 : lbSym2.res.st.mem = [] := rfl
private theorem lbMemNil6 : lbSym6.res.st.mem = [] := rfl
private theorem lbMemNil8 : lbSym8.res.st.mem = [] := rfl

/-- One byte of the stream (`5` steps, `CODE_leb_loop[1..5]`). -/
private theorem leb_byte {image : Image} {R : Word} (hcode : CodeAt image R CODE_leb_loop)
    {srcBase : Nat} {stream : List Byte} (hsrcHi : srcBase + stream.length ≤ 0x1000000)
    (j : Nat) (hj : j < stream.length) (acc : Word) (s : MachineState)
    (hpc : s.pc = R + 4#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (srcBase + j))
    (h28 : s.getReg .x28 = acc)
    (hb : s.getByte (BitVec.ofNat 64 (srcBase + j)) = stream.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte stream j) 0#64 then R + 24#64 else R + 4#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + (j + 1)) ∧
      t.getReg .x5 = sbyte stream j ∧
      t.getReg .x28 = accStep stream acc j ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x28] s t := by
  have hf1 : fetch image s = some (.base (.LB .x5 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 0x00010283#32 rfl s (by rw [hpc])]; rfl
  have ha1 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + j) := by
    rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv1 : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [ha1]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst1 := Steps.of_lb hf1 hv1
  set s1 := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_5 : s1.getReg .x5 = sbyte stream j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x5 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst2 := symRun_reloc lbSym2 lbIndep2 (CodeAt.sub hcode 2 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, lbSym2.res, Oblig.all])
  set t := lbSym2.res.st.toState s1 (lbSym2.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
  have hreg2 : RegsPreserved [.x2, .x28] s1 t := SymState.regsPreserved lbPres2 s1 _
  have hmem2 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil lbMemNil2 s1 _
  have hreg1 : RegsPreserved [.x5] s s1 := fun r hr => hs1_ne r (by intro he; subst he; exact hr (by simp))
  refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [lbSym2.res]) (by simp [lbSym2.res]),
    ?_, ?_, (hreg2 .x5 (by decide)).trans hs1_5, ?_, fun a => (hmem2 a).trans (hs1_mem a),
    hreg1.trans hreg2 (by decide) (by decide)⟩
  · rw [ht, SymState.toState_pc]
    simp only [lbSym2.res, E.eval, CmpOp.eval, hs1_5]
    cases hs : BitVec.slt (sbyte stream j) 0#64
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [lbSym2.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), h2, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [lbSym2.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x28 (by decide), h28, hs1_5]; rfl

/-- Fold `n + 1` bytes of one word (`5 * (n + 1)` steps). -/
private theorem leb_bytes {image : Image} {R : Word} (hcode : CodeAt image R CODE_leb_loop)
    {srcBase : Nat} {stream : List Byte} (hsrcHi : srcBase + stream.length ≤ 0x1000000) :
    ∀ n j (acc : Word) (s : MachineState), j + n + 1 ≤ stream.length →
      (∀ k ∈ List.range' j n, BitVec.slt (sbyte stream k) 0#64 = false) →
      BitVec.slt (sbyte stream (j + n)) 0#64 = true →
      s.pc = R + 4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (srcBase + j) →
      s.getReg .x28 = acc →
      (∀ k, j ≤ k → k < stream.length → s.getByte (BitVec.ofNat 64 (srcBase + k)) = stream.getD k 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧
        t.pc = R + 24#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (srcBase + (j + n + 1)) ∧
        t.getReg .x5 = sbyte stream (j + n) ∧
        t.getReg .x28 = accFrom stream acc j (n + 1) ∧
        (∀ a, t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro j acc s hlt _ hlast hpc h2 h28 hmem
    obtain ⟨t, hst, htpc, ht2, ht5, ht28, htmem, hreg⟩ :=
      leb_byte hcode hsrcHi j (by omega) acc s hpc h2 h28 (hmem j le_rfl (by omega))
    rw [Nat.add_zero] at hlast
    refine ⟨t, hst, by rw [htpc, hlast]; rfl, ht2, by rw [Nat.add_zero]; exact ht5,
      ht28, htmem, hreg⟩
  | succ n ih =>
    intro j acc s hlt hmid hlast hpc h2 h28 hmem
    have hj0 : BitVec.slt (sbyte stream j) 0#64 = false := hmid j (List.mem_range'.mpr ⟨0, by omega, by omega⟩)
    obtain ⟨t1, hst1, ht1pc, ht12, _, ht128, ht1mem, hreg1⟩ :=
      leb_byte hcode hsrcHi j (by omega) acc s hpc h2 h28 (hmem j le_rfl (by omega))
    obtain ⟨t, hst, htpc, ht2, ht5, ht28, htmem, hreg⟩ :=
      ih (j + 1) (accStep stream acc j) t1 (by omega)
        (fun k hk => hmid k (by
          rw [List.mem_range'] at hk ⊢; obtain ⟨m, hm, rfl⟩ := hk; exact ⟨m + 1, by omega, by omega⟩))
        (by rw [show j + 1 + n = j + (n + 1) by omega]; exact hlast)
        (by rw [ht1pc, hj0]; rfl) ht12 ht128
        (fun k h1 h2 => by rw [getByte_of_memEq ht1mem]; exact hmem k (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc,
      by rw [ht2]; congr 1; omega, by rw [show j + (n + 1) = j + 1 + n by omega]; exact ht5,
      by rw [accFrom]; exact ht28, fun a => (htmem a).trans (ht1mem a),
      hreg1.trans hreg (by decide) (by decide)⟩

/-- One output word `d < N` (`dwSteps offs dists d` steps). -/
private theorem leb_word {image : Image} {R : Word} (hcode : CodeAt image R CODE_leb_loop)
    {srcBase dstBase N : Nat} {stream : List Byte} {offs dists : List Nat} {target : Nat → Word}
    (hsrcHi : srcBase + stream.length ≤ 0x1000000)
    (hdst8 : dstBase % 8 = 0) (hdstHi : dstBase + 8 * N ≤ 0x1000000)
    (d : Nat) (hd : d < N) (hok : DwOk dstBase stream offs dists target d)
    (hinp : d + 1 < N → dstBase + 8 * d + 8 ≤ srcBase + offs.getD (d + 1) 0)
    (s : MachineState) (hpc : s.pc = R)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (srcBase + offs.getD d 0))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * d))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (dstBase + 8 * N))
    (hprev : ∀ i < d, s.getMem (BitVec.ofNat 64 (dstBase + 8 * i)) = target i)
    (hsrc : ∀ k, offs.getD d 0 ≤ k → k < stream.length →
      s.getByte (BitVec.ofNat 64 (srcBase + k)) = stream.getD k 0#8) :
    ∃ t, Steps image s (dwSteps offs dists d) (dwSteps offs dists d) t ∧
      t.pc = (if d + 1 < N then R else R + 56#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + offs.getD (d + 1) 0) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * (d + 1)) ∧
      (∀ i < d + 1, t.getMem (BitVec.ofNat 64 (dstBase + 8 * i)) = target i) ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (dstBase + 8 * d) → t.getMem a = s.getMem a) ∧
      (d + 1 < N → ∀ k, offs.getD (d + 1) 0 ≤ k → k < stream.length →
        t.getByte (BitVec.ofNat 64 (srcBase + k)) = stream.getD k 0#8) ∧
      RegsPreserved [.x2, .x5, .x6, .x28, .x29] s t := by
  obtain ⟨ho_lt, ho_le, hmid, hlast, hcase⟩ := hok
  set o0 := offs.getD d 0; set o1 := offs.getD (d + 1) 0; set dist := dists.getD d 0
  set n := o1 - o0 - 1
  -- 0: addi x28, x0, 0
  have hst0 := symRun_reloc lbSym0 lbIndep0 (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, lbSym0.res, Oblig.all])
  set s0 := lbSym0.res.st.toState s (lbSym0.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs0
  have hreg0 : RegsPreserved [.x28] s s0 := SymState.regsPreserved lbPres0 s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil lbMemNil0 s _
  have hs0pc : s0.pc = R + 4#64 := by rw [hs0, SymState.toState_pc]; simp only [lbSym0.res, E.eval]; bv_omega
  have hs0_28 : s0.getReg .x28 = 0#64 := by rw [hs0, SymState.toState_getReg]; rfl
  -- 1..5: read o1 - o0 bytes
  obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_5, hs1_28, hs1_mem, hreg1⟩ :=
    leb_bytes hcode hsrcHi n o0 0#64 s0 (by omega) hmid (by rw [show o0 + n = o1 - 1 by omega]; exact hlast)
      hs0pc ((hreg0 .x2 (by decide)).trans h2) hs0_28
      (fun k h1 h2 => by rw [getByte_of_memEq hmem0]; exact hsrc k h1 h2)
  have hacc_eq : accFrom stream 0#64 o0 (n + 1) = dwAcc stream offs d := by
    unfold dwAcc; congr 1; omega
  rw [hacc_eq] at hs1_28
  rw [show o0 + n = o1 - 1 by omega] at hs1_5
  rw [show o0 + n + 1 = o1 by omega] at hs1_2
  -- 6..7: addi x28, x28, 63; bltu x28, x5, store (+16 -> R + 44)
  have hst6 := symRun_reloc lbSym6 lbIndep6 (CodeAt.sub hcode 6 2 (by decide)) s1
    hs1pc (by simp [Result.obligs, lbSym6.res, Oblig.all])
  set s2 := lbSym6.res.st.toState s1 (lbSym6.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved lbPres6 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil lbMemNil6 s1 _
  have hs2_28 : s2.getReg .x28 = dwAcc stream offs d + 63#64 := by
    rw [hs2, SymState.toState_getReg]
    simp only [lbSym6.res, RegFile.get, E.eval, BinOp.eval, hs1_28]
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (srcBase + o1) := (hreg2 .x2 (by decide)).trans hs1_2
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * d) :=
    (hreg2 .x6 (by decide)).trans ((hreg1 .x6 (by decide)).trans ((hreg0 .x6 (by decide)).trans h6))
  have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (dstBase + 8 * N) :=
    (hreg2 .x7 (by decide)).trans ((hreg1 .x7 (by decide)).trans ((hreg0 .x7 (by decide)).trans h7))
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => (hmem2 a).trans ((hs1_mem a).trans (hmem0 a))
  -- Resolve literal vs backref into a unified pre-store state `s3`
  have hpre : ∃ s3, Steps image s2 (if dist = 0 then 0 else 3) (if dist = 0 then 0 else 3) s3 ∧
      s3.pc = R + 44#64 ∧
      s3.getReg .x2 = BitVec.ofNat 64 (srcBase + o1) ∧
      s3.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * d) ∧
      s3.getReg .x7 = BitVec.ofNat 64 (dstBase + 8 * N) ∧
      s3.getReg .x28 = target d ∧
      (∀ a, s3.getMem a = s.getMem a) ∧
      RegsPreserved [.x28, .x29] s2 s3 := by
    by_cases hdist : dist = 0
    · rw [if_pos hdist] at hcase ⊢
      obtain ⟨hult, hval⟩ := hcase
      have hs2pc : s2.pc = R + 44#64 := by
        rw [hs2, SymState.toState_pc]
        simp only [lbSym6.res, E.eval, CmpOp.eval, BinOp.eval, hs1_28, hs1_5, hult, ↓reduceIte]; bv_omega
      exact ⟨s2, Steps.refl _, hs2pc, hs2_2, hs2_6, hs2_7, hs2_28.trans hval, hs2_mem, fun _ _ => rfl⟩
    · rw [if_neg hdist] at hcase ⊢
      obtain ⟨hult, hdle, haddr, htgt⟩ := hcase
      have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 8) := by
        rw [hs2, SymState.toState_pc]
        simp only [lbSym6.res, E.eval, CmpOp.eval, BinOp.eval, hs1_28, hs1_5, hult, Bool.false_eq_true, ↓reduceIte]; bv_omega
      have hst8 := symRun_reloc lbSym8 lbIndep8 (CodeAt.sub hcode 8 2 (by decide)) s2 hs2pc
        (by simp [Result.obligs, lbSym8.res, Oblig.all])
      set s2b := lbSym8.res.st.toState s2 (lbSym8.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs2b
      have hreg8 : RegsPreserved [.x29] s2 s2b := SymState.regsPreserved lbPres8 s2 _
      have hmem8 : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil lbMemNil8 s2 _
      have hs2bpc : s2b.pc = R + 40#64 := by
        rw [hs2b, SymState.toState_pc]; simp only [lbSym8.res, E.eval]; bv_omega
      have hs2b_29 : s2b.getReg .x29 = BitVec.ofNat 64 (dstBase + 8 * (d - dist)) := by
        rw [hs2b, SymState.toState_getReg]
        simp only [lbSym8.res, RegFile.get, E.eval, BinOp.eval, hs2_28, hs2_6]
        rw [BitVec.add_comm]; exact haddr
      have hf10 : fetch image s2b = some (.base (.LD .x28 .x29 0#12)) := by
        rw [CodeAt.fetch_at hcode 10 0x000ebe03#32 rfl s2b (by rw [hs2bpc])]; rfl
      obtain ⟨s3, hst10, hs3pc, hs3_28, hs3_ne, hs3_mem⟩ :=
        ld_step (by decide) hf10 hs2b_29 (by omega) (by omega)
      have hreg10 : RegsPreserved [.x28] s2b s3 := fun r hr => hs3_ne r (by intro he; subst he; exact hr (by simp))
      refine ⟨s3, Steps.of_eq (hst8.trans hst10) (by simp [lbSym8.res]) (by simp [lbSym8.res]),
        by rw [hs3pc, hs2bpc, BitVec.add_assoc]; rfl,
        (hs3_ne .x2 (by decide)).trans ((hreg8 .x2 (by decide)).trans hs2_2),
        (hs3_ne .x6 (by decide)).trans ((hreg8 .x6 (by decide)).trans hs2_6),
        (hs3_ne .x7 (by decide)).trans ((hreg8 .x7 (by decide)).trans hs2_7),
        by rw [hs3_28, hmem8, hs2_mem, hprev (d - dist) (by omega), htgt],
        fun a => (hs3_mem a).trans ((hmem8 a).trans (hs2_mem a)),
        hreg8.trans hreg10 (by decide) (by decide)⟩
  obtain ⟨s3, hstP, hs3pc, hs3_2, hs3_6, hs3_7, hs3_28, hs3_mem, hregP⟩ := hpre
  -- 11..13: sd x28, 0(x6); addi x6, x6, 8; bltu x6, x7, word_loop
  have hst11 := symRun_reloc lbSym11 lbIndep11 (CodeAt.sub hcode 11 3 (by decide)) s3
    hs3pc (by
      simp only [Result.obligs, lbSym11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := lbSym11.res.st.toState s3 (lbSym11.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with ht
  have hreg11 : RegsPreserved [.x6] s3 t := SymState.regsPreserved lbPres11 s3 _
  have ht_mem : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (dstBase + 8 * d) then target d else s.getMem a := fun a => by
    rw [ht, SymState.toState_getMem]
    simp only [lbSym11.res, memEval, Addr.eval, E.eval, hs3_6, hs3_28, BitVec.add_zero, hs3_mem]
  refine ⟨t, Steps.of_eq ((((hst0.trans hst1).trans hst6).trans hstP).trans hst11)
    (by simp only [lbSym0.res, lbSym6.res, lbSym11.res, dwSteps]; split_ifs <;> omega)
    (by simp only [lbSym0.res, lbSym6.res, lbSym11.res, dwSteps]; split_ifs <;> omega),
    ?_, (hreg11 .x2 (by decide)).trans hs3_2, ?_, ?_, ?_, ?_,
    fun r hr => by
      have h2' : r ≠ .x2 := fun h => hr (by subst h; decide)
      have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h6' : r ≠ .x6 := fun h => hr (by subst h; decide)
      have h28' : r ≠ .x28 := fun h => hr (by subst h; decide)
      have h29' : r ≠ .x29 := fun h => hr (by subst h; decide)
      rw [hreg11 r (by simp [h6']), hregP r (by simp [h28', h29']), hreg2 r (by simp [h28']),
        hreg1 r (by simp [h2', h5', h28']), hreg0 r (by simp [h28'])]⟩
  · rw [ht, SymState.toState_pc]
    simp only [lbSym11.res, E.eval, CmpOp.eval, BinOp.eval, hs3_6, hs3_7, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (dstBase + 8 * d + 8)) (BitVec.ofNat 64 (dstBase + 8 * N)) = decide (d + 1 < N) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < N
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [lbSym11.res, RegFile.get, E.eval, BinOp.eval, hs3_6, bv_ofNat_add]
    congr 1
  · intro i hi
    rw [ht_mem]
    by_cases hid : i = d
    · rw [hid, if_pos rfl]
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hprev i (by omega)
  · intro a ha; rw [ht_mem, if_neg ha]
  · intro hlt k hk1 hk2
    have hwin := hinp hlt
    unfold MachineState.getByte
    rw [ht_mem, if_neg (fun h => by
      have h' := congrArg BitVec.toNat h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
    exact hsrc k (by omega) hk2

/-- Loop over remaining `cnt` words starting at `d`. -/
private theorem leb_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_leb_loop)
    {srcBase dstBase N : Nat} {stream : List Byte} {offs dists : List Nat} {target : Nat → Word}
    (hsrcHi : srcBase + stream.length ≤ 0x1000000)
    (hdst8 : dstBase % 8 = 0) (hdstHi : dstBase + 8 * N ≤ 0x1000000)
    (hok : ∀ i < N, DwOk dstBase stream offs dists target i)
    (hinp : ∀ i, i + 1 < N → dstBase + 8 * i + 8 ≤ srcBase + offs.getD (i + 1) 0) :
    ∀ cnt d (s : MachineState), 1 ≤ cnt → d + cnt = N →
      s.pc = R →
      s.getReg .x2 = BitVec.ofNat 64 (srcBase + offs.getD d 0) →
      s.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * d) →
      s.getReg .x7 = BitVec.ofNat 64 (dstBase + 8 * N) →
      (∀ i < d, s.getMem (BitVec.ofNat 64 (dstBase + 8 * i)) = target i) →
      (∀ k, offs.getD d 0 ≤ k → k < stream.length →
        s.getByte (BitVec.ofNat 64 (srcBase + k)) = stream.getD k 0#8) →
      ∃ t, Steps image s (dwStepsFrom offs dists d cnt) (dwStepsFrom offs dists d cnt) t ∧
        t.pc = R + 56#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (srcBase + offs.getD N 0) ∧
        t.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * N) ∧
        (∀ i < N, t.getMem (BitVec.ofNat 64 (dstBase + 8 * i)) = target i) ∧
        (∀ a : Word, a.toNat < dstBase ∨ dstBase + 8 * N ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x28, .x29] s t := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h1; omega
  | succ cnt ih =>
    intro d s _ hdn hpc h2 h6 h7 hprev hsrc
    cases cnt with
    | zero =>
      have hdN : d + 1 = N := by omega
      obtain ⟨t, hst, htpc, ht2, ht6, hdone, hne, _, hreg⟩ :=
        leb_word hcode hsrcHi hdst8 hdstHi d (by omega) (hok d (by omega)) (hinp d) s hpc h2 h6 h7 hprev hsrc
      refine ⟨t, Steps.of_eq hst (by simp [dwStepsFrom]) (by simp [dwStepsFrom]),
        by rw [htpc, if_neg (by omega)], by rw [ht2, hdN], by rw [ht6, hdN],
        by rw [← hdN]; exact hdone,
        fun a ha => hne a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
        hreg⟩
    | succ cnt' =>
      obtain ⟨t1, hst1, ht1pc, ht12, ht16, ht1done, ht1ne, ht1src, hreg1⟩ :=
        leb_word hcode hsrcHi hdst8 hdstHi d (by omega) (hok d (by omega)) (hinp d) s hpc h2 h6 h7 hprev hsrc
      obtain ⟨t, hst, htpc, ht2, ht6, htdone, htout, hreg⟩ :=
        ih (d + 1) t1 (by omega) (by omega) (by rw [ht1pc, if_pos (by omega)]) ht12 ht16
          ((hreg1 .x7 (by decide)).trans h7) ht1done (ht1src (by omega))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by simp [dwStepsFrom]) (by simp [dwStepsFrom]),
        htpc, ht2, ht6, htdone,
        fun a ha => (htout a ha).trans (ht1ne a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)),
        hreg1.trans hreg (by decide) (by decide)⟩

/-- Main generic LEB+backref theorem for `CODE_leb_loop` (`N ≥ 1` words). -/
theorem leb_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_leb_loop)
    {srcBase dstBase N : Nat} {stream : List Byte} {offs dists : List Nat} {target : Nat → Word}
    (hN : 1 ≤ N) (ho0 : offs.getD 0 0 = 0)
    (hsrcHi : srcBase + stream.length ≤ 0x1000000)
    (hdst8 : dstBase % 8 = 0) (hdstHi : dstBase + 8 * N ≤ 0x1000000)
    (hok : ∀ i < N, DwOk dstBase stream offs dists target i)
    (hinp : ∀ i, i + 1 < N → dstBase + 8 * i + 8 ≤ srcBase + offs.getD (i + 1) 0)
    (s : MachineState) (hpc : s.pc = R)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 dstBase)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (dstBase + 8 * N))
    (hsrc : ∀ k < stream.length, s.getByte (BitVec.ofNat 64 (srcBase + k)) = stream.getD k 0#8) :
    ∃ t, Steps image s (dwStepsFrom offs dists 0 N) (dwStepsFrom offs dists 0 N) t ∧
      t.pc = R + 56#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + offs.getD N 0) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dstBase + 8 * N) ∧
      (∀ i < N, t.getMem (BitVec.ofNat 64 (dstBase + 8 * i)) = target i) ∧
      (∀ a : Word, a.toNat < dstBase ∨ dstBase + 8 * N ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x28, .x29] s t :=
  leb_loop hcode hsrcHi hdst8 hdstHi hok hinp N 0 s hN (Nat.zero_add N) hpc
    (by rw [ho0, Nat.add_zero]; exact h2) (by simpa using h6) h7
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun k _ hk => hsrc k hk)

end ShrincsGolfCandidate.S2769.Machine.LebDec
