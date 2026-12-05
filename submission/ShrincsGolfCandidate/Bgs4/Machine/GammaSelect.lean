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

private theorem tableAccess (i w : Nat) (hi : i < 1744) (hw : i + w ≤ 1744)
    (hal : (SEL_LO + i) % w = 0) : accessValid (SEL_BASE + BitVec.ofNat 64 i) w = true := by
  apply accessValid_of_nat
  · rw [sel_addr_toNat i hi]
    unfold SEL_LO MEMORY_BYTES at *
    omega
  · rwa [sel_addr_toNat i hi]

private theorem tableByte {s : MachineState} (h : SelTableAt s) (i : Nat) (hi : i < 1744) :
    s.getByte (SEL_BASE + BitVec.ofNat 64 i) = gammaVerifyByte i :=
  (h i hi).trans (gammaVerifyByte_eq i hi).symm

private def frag (i n : Nat) : List (BitVec 32) := (gammaSelectCode.drop i).take n

/-- The two anchor-address instructions run in the caller's free slots. The
    appended body uses the original instruction indices starting at two. -/
private theorem bodySub {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2))
    (i len : Nat) (hi : 2 ≤ i) (hlen : i + len ≤ 24) :
    CodeAt image (offset base i) (frag i len) := by
  have hc : (gammaSelectCode.drop 2).length = 22 := rfl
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

shrincs_block symBitAddr := symRun {} (frag 7 2) 0x1000#64 3
shrincs_block symBitValue := symRun {} (frag 10 7) 0x1000#64 8
shrincs_block symBitZero := symRun {} (frag 17 3) 0x1000#64 4
shrincs_block symBitNonzero := symRun {} (frag 18 2) 0x1000#64 3
shrincs_block symGapInit := symRun {} (frag 5 2) 0x1000#64 3
shrincs_block symGapFinish := symRun {} (frag 20 3) 0x1000#64 4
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

private def StreamAt (tableBase : Word) (disp : BitVec 12) (s : MachineState) : Prop :=
  ∀ i < 1576,
    let addr := tableBase + signExtend12 disp + BitVec.ofNat 64 i
    accessValid addr 1 = true ∧ s.getByte addr = gammaByte i

private theorem Run.stream {clob : List Reg} {image : Image} {s t : MachineState} {n : Nat}
    {tableBase : Word} {disp : BitVec 12} (h : Run clob image s t n)
    (ht : StreamAt tableBase disp s) : StreamAt tableBase disp t := by
  intro i hi
  exact ⟨(ht i hi).1, by unfold MachineState.getByte; rw [h.mem]; exact (ht i hi).2⟩

private theorem anchoredStream {s : MachineState} (tab : SelTableAt s) : StreamAt SEL_BASE 168#12 s := by
  intro i hi
  have ha : SEL_BASE + signExtend12 168#12 + BitVec.ofNat 64 i = SEL_BASE + BitVec.ofNat 64 (168 + i) := by
    rw [BitVec.add_assoc, show signExtend12 168#12 = BitVec.ofNat 64 168 by rfl, bv_ofNat_add]
  dsimp
  rw [ha]
  refine ⟨tableAccess _ 1 (by omega) (by omega) (Nat.mod_one _), ?_⟩
  rw [tableByte tab _ (by omega), gammaVerifyByte, if_neg (by omega), Nat.add_sub_cancel_left]

private theorem signStream {s : MachineState} (tab : SignTableAt s) : StreamAt SIGN_SEL_BASE 0#12 s := by
  intro i hi
  dsimp
  rw [show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  refine ⟨accessValid_of_nat _ 1 ?_ (Nat.mod_one _), (tab i hi).trans (gammaStreamByte_eq i hi).symm⟩
  rw [signSel_addr_toNat i hi]
  unfold SIGN_SEL_LO MEMORY_BYTES
  omega

private theorem loopSub {image : Image} {base : Word} {load : BitVec 32}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (i len : Nat) (hi : 5 ≤ i) (hlen : i + len ≤ 24) :
    CodeAt image (offset base i) (((gammaLoopCode load).drop (i - 5)).take len) := by
  have hc : (gammaLoopCode load).length = 19 := rfl
  have hs := CodeAt.sub code (i - 5) len (by rw [hc]; omega)
  rwa [offset_add, show 5 + (i - 5) = i by omega] at hs

private theorem loopFetch {image : Image} {base : Word} {load : BitVec 32}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (i : Nat) (hi : 5 ≤ i) (w : BitVec 32)
    (hw : (gammaLoopCode load)[i - 5]? = some w) (s : MachineState)
    (pc : s.pc = offset base i) : fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at code (i - 5) w hw s
  rw [offset_add, show 5 + (i - 5) = i by omega]
  exact pc

private theorem bit_addr (tableBase : Word) (disp : BitVec 12) (p : Word) :
    (p >>> 3) + tableBase + signExtend12 disp =
      tableBase + signExtend12 disp + BitVec.ofNat 64 (p.toNat / 8) := by
  rw [shr3, BitVec.add_comm _ (signExtend12 disp), BitVec.add_comm _ tableBase, ← BitVec.add_assoc]
  rw [BitVec.add_comm (signExtend12 disp) tableBase]

/-- One iteration of the bit reader, including both conditional branches. -/
private theorem bitStep {image : Image} {base tableBase p a r : Word} {load : BitVec 32} {disp : BitVec 12} {s : MachineState}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (hload : decodeInstruction load = some (.base (.LBU .x12 .x12 disp)))
    (hpc : s.pc = offset base 7)
    (hp : s.getReg .x28 = p) (ha : s.getReg .x10 = a) (hr : s.getReg .x30 = r)
    (hbase : s.getReg .x2 = tableBase) (htab : StreamAt tableBase disp s) (hbound : p.toNat < 12608) :
    let a' := (a <<< 1) + gammaBit p
    let r' := (if a' = 0#64 then r + 2#64 else r) + 0xffffffffffffffff#64
    ∃ t, Run BitClob image s t (if a' = 0#64 then 13 else 12) ∧
      t.pc = (if r' = 0#64 then offset base 20 else offset base 7) ∧
      t.getReg .x28 = p + 1 ∧ t.getReg .x10 = a' ∧ t.getReg .x30 = r' := by
  let a' := (a <<< 1) + gammaBit p
  let r' := (if a' = 0#64 then r + 2#64 else r) + 0xffffffffffffffff#64
  change ∃ t, Run BitClob image s t (if a' = 0#64 then 13 else 12) ∧
    t.pc = (if r' = 0#64 then offset base 20 else offset base 7) ∧
    t.getReg .x28 = p + 1 ∧ t.getReg .x10 = a' ∧ t.getReg .x30 = r'
  have subA : CodeAt image (offset base 7) (frag 7 2) := loopSub code 7 2 (by decide) (by decide)
  have st1 := symRun_reloc symBitAddr rfl subA s hpc trivial
  set s1 := symBitAddr.res.st.toState s (symBitAddr.res.pc.eval s + (offset base 7 - 0x1000#64))
  have run1 : Run BitClob image s s1 2 :=
    ⟨st1, symRegs (r := symBitAddr.res) rfl, SymState.memEq_of_nil (st := symBitAddr.res.st) rfl s _⟩
  have pc1 : s1.pc = offset base 9 := by
    exact relocate base 7 8#64
  have addr1 : s1.getReg .x12 + signExtend12 disp = tableBase + signExtend12 disp + BitVec.ofNat 64 (p.toNat / 8) := by
    simp only [s1, SymState.toState_getReg, symBitAddr.res, RegFile.get, E.eval, BinOp.eval, hp, hbase]
    exact bit_addr tableBase disp p
  have fetch1 : fetch image s1 = some (.base (.LBU .x12 .x12 disp)) :=
    (loopFetch code 9 (by decide) load rfl s1 pc1).trans hload
  have hi : p.toNat / 8 < 1576 := by omega
  have st2 := Steps.of_lbu fetch1 (by rw [addr1]; exact (htab _ hi).1)
  set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x12 + signExtend12 disp)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run BitClob image s s2 3 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 10 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 9 1
  have byte2 : s2.getReg .x12 = (gammaByte (p.toNat / 8)).zeroExtend 64 := by
    change ((s1.setReg .x12 _).setPC _).getReg .x12 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1,
      (run1.stream htab _ hi).2]
  have pos2 : s2.getReg .x28 = p := by
    change ((s1.setReg .x12 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x28 _ (by decide)]
    exact (SymState.regsPreserved (st := symBitAddr.res.st) (clob := [.x12]) rfl s _ .x28 (by decide)).trans hp
  have val2 : s2.getReg .x10 = a := by
    rw [show s2.getReg .x10 = s1.getReg .x10 from rfl]
    exact (SymState.regsPreserved (st := symBitAddr.res.st) (clob := [.x12]) rfl s _ .x10 (by decide)).trans ha
  have rem2 : s2.getReg .x30 = r := by
    rw [show s2.getReg .x30 = s1.getReg .x30 from rfl]
    exact (SymState.regsPreserved (st := symBitAddr.res.st) (clob := [.x12]) rfl s _ .x30 (by decide)).trans hr
  have subV : CodeAt image (offset base 10) (frag 10 7) := loopSub code 10 7 (by decide) (by decide)
  have st3 := symRun_reloc symBitValue rfl subV s2 pc2 trivial
  set s3 := symBitValue.res.st.toState s2 (symBitValue.res.pc.eval s2 + (offset base 10 - 0x1000#64))
  have run3 : Run BitClob image s s3 10 := run2.trans
    ⟨st3, symRegs (r := symBitValue.res) rfl, SymState.memEq_of_nil (st := symBitValue.res.st) rfl s2 _⟩
  have pc3 : s3.pc = (if a' = 0#64 then offset base 17 else offset base 18) := by
    simp only [s3, SymState.toState_pc, symBitValue.res, E.eval, BinOp.eval, CmpOp.eval,
      byte2, pos2, val2, show (1#64 : Word).toNat % 64 = 1 from rfl]
    change (if (a' != 0#64) = true then 4128#64 else 4124#64) +
      (offset base 10 - 4096#64) = _
    by_cases hz : a' = 0#64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 10 28#64
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte]
      exact relocate base 10 32#64
  have pos3 : s3.getReg .x28 = p + 1 := by
    simp only [s3, SymState.toState_getReg, symBitValue.res, RegFile.get, E.eval, BinOp.eval, pos2]
    rfl
  have val3 : s3.getReg .x10 = a' := by
    simp only [s3, SymState.toState_getReg, symBitValue.res, RegFile.get, E.eval, BinOp.eval,
      byte2, pos2, val2, show (1#64 : Word).toNat % 64 = 1 from rfl]
    rfl
  have rem3 : s3.getReg .x30 = r :=
    (SymState.regsPreserved (st := symBitValue.res.st) (clob := [.x10,.x12,.x14,.x28]) rfl s2 _ .x30 (by decide)).trans rem2
  by_cases hz : a' = 0#64
  · have subZ : CodeAt image (offset base 17) (frag 17 3) := loopSub code 17 3 (by decide) (by decide)
    have st4 := symRun_reloc symBitZero rfl subZ s3 (by simpa only [hz, if_true] using pc3) trivial
    set s4 := symBitZero.res.st.toState s3 (symBitZero.res.pc.eval s3 + (offset base 17 - 0x1000#64))
    have step4 : Run BitClob image s3 s4 3 :=
      ⟨st4, symRegs (r := symBitZero.res) rfl, SymState.memEq_of_nil (st := symBitZero.res.st) rfl s3 _⟩
    have rr : r' = r + 1#64 := by
      change (if a' = 0#64 then r + 2#64 else r) + 0xffffffffffffffff#64 = _
      rw [if_pos hz, BitVec.add_assoc]
      rw [show (2#64 + 0xffffffffffffffff#64 : Word) = 1#64 by decide]
    refine ⟨s4, (run3.trans step4).of_eq (by simp only [hz, if_true]), ?_, ?_, ?_, ?_⟩
    · simp only [s4, SymState.toState_pc, symBitZero.res, E.eval, BinOp.eval, CmpOp.eval, rem3, rr]
      change (if (r + 1#64 != 0#64) = true then 0xfd8#64 else 0x100c#64) +
        (offset base 17 - 0x1000#64) = (if r + 1#64 = 0#64 then _ else _)
      by_cases h : r + 1#64 = 0#64
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact relocate base 17 12#64
      · simp only [h, bne_iff_ne.mpr h, ↓reduceIte]
        exact relocate base 17 0xffffffffffffffd8#64
    · exact (SymState.regsPreserved (st := symBitZero.res.st) (clob := [.x30]) rfl s3 _ .x28 (by decide)).trans pos3
    · exact (SymState.regsPreserved (st := symBitZero.res.st) (clob := [.x30]) rfl s3 _ .x10 (by decide)).trans val3
    · simp only [s4, SymState.toState_getReg, symBitZero.res, RegFile.get, E.eval, BinOp.eval, rem3, rr]
  · have subN : CodeAt image (offset base 18) (frag 18 2) := loopSub code 18 2 (by decide) (by decide)
    have st4 := symRun_reloc symBitNonzero rfl subN s3 (by simpa only [hz, if_false] using pc3) trivial
    set s4 := symBitNonzero.res.st.toState s3 (symBitNonzero.res.pc.eval s3 + (offset base 18 - 0x1000#64))
    have step4 : Run BitClob image s3 s4 2 :=
      ⟨st4, symRegs (r := symBitNonzero.res) rfl, SymState.memEq_of_nil (st := symBitNonzero.res.st) rfl s3 _⟩
    have rr : r' = r + 0xffffffffffffffff#64 := by
      change (if a' = 0#64 then r + 2#64 else r) + 0xffffffffffffffff#64 = _
      rw [if_neg hz]
    refine ⟨s4, (run3.trans step4).of_eq (by simp only [hz, if_false]), ?_, ?_, ?_, ?_⟩
    · simp only [s4, SymState.toState_pc, symBitNonzero.res, E.eval, BinOp.eval, CmpOp.eval, rem3, rr]
      change (if (r + 0xffffffffffffffff#64 != 0#64) = true then 0xfd4#64 else 0x1008#64) +
        (offset base 18 - 0x1000#64) = (if r + 0xffffffffffffffff#64 = 0#64 then _ else _)
      by_cases h : r + 0xffffffffffffffff#64 = 0#64
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact relocate base 18 8#64
      · simp only [h, bne_iff_ne.mpr h, ↓reduceIte]
        exact relocate base 18 0xffffffffffffffd4#64
    · exact (SymState.regsPreserved (st := symBitNonzero.res.st) (clob := [.x30]) rfl s3 _ .x28 (by decide)).trans pos3
    · exact (SymState.regsPreserved (st := symBitNonzero.res.st) (clob := [.x30]) rfl s3 _ .x10 (by decide)).trans val3
    · simp only [s4, SymState.toState_getReg, symBitNonzero.res, RegFile.get, E.eval, BinOp.eval, rem3, rr]

private theorem readLoop {image : Image} {base tableBase : Word} {load : BitVec 32} {disp : BitVec 12}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (hload : decodeInstruction load = some (.base (.LBU .x12 .x12 disp))) (fuel : Nat)
    {s : MachineState} {p a r : Word} {g : GammaGap}
    (read : gammaRead fuel p a r = some g)
    (pc : s.pc = offset base 7)
    (pos : s.getReg .x28 = p) (acc : s.getReg .x10 = a) (count : s.getReg .x30 = r)
    (hbase : s.getReg .x2 = tableBase) (tab : StreamAt tableBase disp s) :
    ∃ t, Run BitClob image s t g.cost ∧ t.pc = offset base 20 ∧
      t.getReg .x28 = g.pos ∧ t.getReg .x10 = g.value := by
  induction fuel generalizing s p a r g with
  | zero => simp [gammaRead] at read
  | succ fuel ih =>
    rw [gammaRead] at read
    split at read
    · rename_i hbound
      let a' := (a <<< 1) + gammaBit p
      let r' := (if a' = 0#64 then r + 2#64 else r) + 0xffffffffffffffff#64
      let cost := if a' = 0#64 then 13 else 12
      change (if r' = 0#64 then some ⟨p + 1, a', cost⟩
        else (gammaRead fuel (p + 1) a' r').map (fun g => { g with cost := cost + g.cost })) = some g at read
      obtain ⟨u, run, upc, upos, uacc, ucount⟩ := bitStep code hload pc pos acc count hbase tab hbound
      change u.pc = (if r' = 0#64 then offset base 20 else offset base 7) at upc
      by_cases last : r' = 0#64
      · rw [if_pos last, Option.some.injEq] at read
        subst g
        rw [if_pos last] at upc
        exact ⟨u, run, upc, upos, uacc⟩
      · rw [if_neg last, Option.map_eq_some_iff] at read
        obtain ⟨mid, hmid, rfl⟩ := read
        rw [if_neg last] at upc
        obtain ⟨t, hrun, hpc, hp, ha⟩ := ih hmid upc
          upos uacc ucount ((run.regs .x2 (by decide)).trans hbase) (run.stream tab)
        exact ⟨t, run.trans hrun, hpc, hp, ha⟩
    · simp at read

private theorem dec (n : Nat) (hn : n < 5352) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
  bv_ofNat_add_neg1 (by omega)

private theorem word_nonzero {n : Nat} (hn : n < 5352) (hpos : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  apply hpos
  have hn' := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at hn'

private theorem advanceRun {image : Image} {base tableBase : Word} {load : BitVec 32} {disp : BitVec 12}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (hload : decodeInstruction load = some (.base (.LBU .x12 .x12 disp))) {n : Nat} (hn : n + 1 < 5352)
    {s : MachineState} {c out : GammaCursor}
    (advance : gammaAdvance c = some out)
    (pc : s.pc = offset base 5) (pos : s.getReg .x28 = c.pos) (rank : s.getReg .x7 = c.rank)
    (count : s.getReg .x31 = BitVec.ofNat 64 (n + 1))
    (hbase : s.getReg .x2 = tableBase) (tab : StreamAt tableBase disp s) :
    ∃ t, Run Clob image s t (out.cost - c.cost) ∧ c.cost ≤ out.cost ∧
      t.pc = (if n = 0 then offset base 23 else offset base 5) ∧
      t.getReg .x28 = out.pos ∧ t.getReg .x7 = out.rank ∧ t.getReg .x31 = BitVec.ofNat 64 n := by
  rw [gammaAdvance, Option.map_eq_some_iff] at advance
  obtain ⟨g, read, rfl⟩ := advance
  have subI : CodeAt image (offset base 5) (frag 5 2) := loopSub code 5 2 (by decide) (by decide)
  have st1 := symRun_reloc symGapInit rfl subI s pc trivial
  set s1 := symGapInit.res.st.toState s (symGapInit.res.pc.eval s + (offset base 5 - 0x1000#64))
  have run1 : Run [.x10,.x30] image s s1 2 :=
    ⟨st1, symRegs (r := symGapInit.res) rfl, SymState.memEq_of_nil (st := symGapInit.res.st) rfl s _⟩
  have pc1 : s1.pc = offset base 7 := relocate base 5 8#64
  obtain ⟨s2, run2, pc2, pos2, val2⟩ :=
    readLoop code hload 21 read pc1 ((run1.regs .x28 (by decide)).trans pos) rfl rfl
      ((run1.regs .x2 (by decide)).trans hbase) (run1.stream tab)
  have rank2 := (run2.regs .x7 (by decide)).trans ((run1.regs .x7 (by decide)).trans rank)
  have count2 := (run2.regs .x31 (by decide)).trans ((run1.regs .x31 (by decide)).trans count)
  have subF : CodeAt image (offset base 20) (frag 20 3) := loopSub code 20 3 (by decide) (by decide)
  have st3 := symRun_reloc symGapFinish rfl subF s2 pc2 trivial
  set s3 := symGapFinish.res.st.toState s2 (symGapFinish.res.pc.eval s2 + (offset base 20 - 0x1000#64))
  have run3 : Run [.x7,.x31] image s2 s3 3 :=
    ⟨st3, symRegs (r := symGapFinish.res) rfl, SymState.memEq_of_nil (st := symGapFinish.res.st) rfl s2 _⟩
  have r1 : Run Clob image s s1 2 := run1.mono (by intro r; cases r <;> decide)
  have r2 : Run Clob image s1 s2 g.cost := run2.mono (by intro r; cases r <;> decide)
  have r3 : Run Clob image s2 s3 3 := run3.mono (by intro r; cases r <;> decide)
  refine ⟨s3, ((r1.trans r2).trans r3).of_eq (by dsimp; omega), by dsimp; omega,
    ?_, (run3.regs .x28 (by decide)).trans pos2, ?_, ?_⟩
  · simp only [s3, SymState.toState_pc, symGapFinish.res, E.eval, BinOp.eval, CmpOp.eval, count2, dec n (by omega)]
    by_cases hz : n = 0
    · subst n
      simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact relocate base 20 12#64
    · simp only [hz, bne_iff_ne.mpr (word_nonzero (by omega) hz), ↓reduceIte]
      exact relocate base 20 0xffffffffffffffc4#64
  · simp only [s3, SymState.toState_getReg, symGapFinish.res, RegFile.get, E.eval, BinOp.eval, val2, rank2]
  · simp only [s3, SymState.toState_getReg, symGapFinish.res, RegFile.get, E.eval, BinOp.eval, count2, dec n (by omega)]

private theorem walkRun {image : Image} {base tableBase : Word} {load : BitVec 32} {disp : BitVec 12}
    (code : CodeAt image (offset base 5) (gammaLoopCode load))
    (hload : decodeInstruction load = some (.base (.LBU .x12 .x12 disp))) (n : Nat) (hn : n < 5352)
    {s : MachineState} {c out : GammaCursor}
    (walk : gammaWalk n c = some out)
    (pc : s.pc = (if n = 0 then offset base 23 else offset base 5))
    (pos : s.getReg .x28 = c.pos) (rank : s.getReg .x7 = c.rank)
    (count : s.getReg .x31 = BitVec.ofNat 64 n)
    (hbase : s.getReg .x2 = tableBase) (tab : StreamAt tableBase disp s) :
    ∃ t, Run Clob image s t (out.cost - c.cost) ∧ c.cost ≤ out.cost ∧
      t.pc = offset base 23 ∧ t.getReg .x7 = out.rank := by
  induction n generalizing s c out with
  | zero =>
    rw [gammaWalk, Option.some.injEq] at walk
    subst out
    exact ⟨s, ⟨by simpa using Steps.refl s, RegsPreserved.refl _ _, fun _ => rfl⟩,
      le_rfl, pc, rank⟩
  | succ n ih =>
    rw [gammaWalk, Option.bind_eq_some_iff] at walk
    obtain ⟨mid, hmid, hout⟩ := walk
    obtain ⟨u, hrun, hcost, hpc, hp, hr, hn'⟩ :=
      advanceRun code hload hn hmid (by simpa using pc) pos rank count hbase tab
    obtain ⟨t, hrun', hcost', hpc', hr'⟩ :=
      ih (by omega) hout hpc hp hr hn' ((hrun.regs .x2 (by decide)).trans hbase) (hrun.stream tab)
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
    (hi : i + 2 ≤ 1744) (hal : i % 2 = 0) :
    s.getHalfword (SEL_BASE + BitVec.ofNat 64 i) = gammaHalfword i := by
  apply BitVec.eq_of_toNat_eq
  rw [getHalfword_toNat_bytes s _ (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega)]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1]
  rw [tableByte tab i (by omega), tableByte tab (i + 1) (by omega)]
  rw [gammaHalfword, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (gammaVerifyByte i).isLt,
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
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = offset base 2 ∧
      t.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)) ∧
      t.getReg .x28 = (gammaAnchor (k / 128)).pos ∧
      RegsPreserved [.x7, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let i := 4 * (k / 128)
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
  have hi : i < 168 := by dsimp [i]; omega
  have st2 := Steps.of_lhu fetch1 (by
    rw [addr1']
    exact tableAccess (i + 2) 2 (by omega) (by omega) (by unfold SEL_LO; dsimp only [i]; omega))
  set s2 := (s1.setReg .x28 ((s1.getHalfword (s1.getReg .x7 + signExtend12 2#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have run2 : Run [.x7, .x28] image s s2 2 := run1.trans (Run.setReg st2 (by decide))
  have pc2 : s2.pc = offset base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1]
    exact offset_add base 1 1
  have pos2 : s2.getReg .x28 = (gammaAnchor (k / 128)).pos := by
    change ((s1.setReg .x28 _).setPC _).getReg .x28 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr1',
      tableHalfword (run1.table tab) _ (by omega) (by dsimp [i]; omega)]
    rfl
  exact ⟨s2, run2.steps, pc2, addr1, pos2, run2.regs, run2.mem⟩

private theorem anchorRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {s : MachineState}
    (k : Nat) (hk : k < 5352) (pc2 : s.pc = offset base 2)
    (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (pos : s.getReg .x28 = (gammaAnchor (k / 128)).pos) (tab : SelTableAt s) :
    ∃ t, Run Clob image s t 3 ∧
      t.pc = (if k % 128 = 0 then offset base 23 else offset base 5) ∧
      t.getReg .x28 = (gammaAnchor (k / 128)).pos ∧
      t.getReg .x7 = (gammaAnchor (k / 128)).rank ∧ t.getReg .x31 = BitVec.ofNat 64 (k % 128) := by
  let i := 4 * (k / 128)
  have hi : i < 168 := by dsimp [i]; omega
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
  have rank3 : s3.getReg .x7 = (gammaAnchor (k / 128)).rank := by
    change ((s.setReg .x7 _).setPC _).getReg .x7 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), addr2,
      tableHalfword tab _ (by omega) (by dsimp [i]; omega)]
    rfl
  have pos3 : s3.getReg .x28 = (gammaAnchor (k / 128)).pos := pos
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
      exact relocate base 3 80#64
    · simp only [hz, beq_eq_false_iff_ne.mpr (word_nonzero (n := k % 128) (by omega) hz), Bool.false_eq_true, ↓reduceIte]
      exact relocate base 3 8#64
  · simp only [s4, SymState.toState_getReg, symAnchorFinish.res, RegFile.get, E.eval, BinOp.eval, idx3, word_mod128 k hk]

/-- Code at the appended entry decodes one index, with no memory writes. -/
theorem selectRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 2) (gammaSelectCode.drop 2)) {s : MachineState} (k : Nat) (hk : k < 5352)
    (pc : s.pc = offset base 2) (block : s.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (4 * (k / 128)))
    (pos : s.getReg .x28 = (gammaAnchor (k / 128)).pos) (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (hbase : s.getReg .x2 = SEL_BASE) (tab : SelTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 + gammaMaxGapCycles ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨pivot, ranA, pcA, posA, rankA, countA⟩ :=
    anchorRun code k hk pc block idx pos tab
  obtain ⟨out, walk, rankOut, costOut⟩ := gammaLookup_spec k hk
  have loop : CodeAt image (offset base 5) (gammaLoopCode 0x0a864603#32) := by
    have hs := CodeAt.sub code 3 19 (by decide)
    rwa [offset_add] at hs
  obtain ⟨u, ranB, _, pcu, ranku⟩ := walkRun loop rfl (k % 128) (by omega) walk
    pcA posA rankA countA ((ranA.regs .x2 (by decide)).trans hbase) (ranA.stream (anchoredStream tab))
  have hu : fetch image u = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [bodyFetch code 23 (by decide) _ (by rfl) u pcu]
    rfl
  have stepRet : Steps image u 1 1 (u.setPC (u.getReg .x5 &&& ~~~1#64)) := by
    refine Steps.step hu ?_ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have total := (ranA.trans ranB).trans (Run.setPC (clob := Clob) stepRet)
  refine ⟨_, _, total.steps, by change 3 + (out.cost - 0) + 1 ≤ _; omega, ?_, ?_, total.regs, total.mem⟩
  · change u.getReg .x5 &&& ~~~1#64 = _
    rw [ranB.regs .x5 (by decide), ranA.regs .x5 (by decide)]
  · simpa only [MachineState.getReg_setPC, ranku] using rankOut

/-- The signer starts at rank zero and bit zero and only enters the loop for positive indices. -/
theorem signSelectRun {image : Image} {base : Word}
    (code : CodeAt image (offset base 5) (gammaLoopCode 0x00064603#32)) {s : MachineState}
    (k : Nat) (hk : k < 5352) (hp : k ≠ 0) (pc : s.pc = offset base 5)
    (rank : s.getReg .x7 = 0#64) (pos : s.getReg .x28 = 0#64) (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (hbase : s.getReg .x2 = SIGN_SEL_BASE) (tab : SignTableAt s) :
    ∃ t n, Steps image s n n t ∧ n ≤ gammaSignMaxGapCycles + 1 ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧ (t.getReg .x7).toNat = d180Sel k ∧
      RegsPreserved Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨out, walk, rankOut, costOut⟩ := gammaSignLookup_spec k hk
  obtain ⟨u, ran, _, pcu, ranku⟩ := walkRun code rfl k hk walk
    (by simpa only [hp, if_false] using pc) pos rank idx hbase (signStream tab)
  have hu : fetch image u = some (.base (.JALR .x0 .x5 0#12)) :=
    (loopFetch code 23 (by decide) _ rfl u pcu).trans rfl
  have stepRet : Steps image u 1 1 (u.setPC (u.getReg .x5 &&& ~~~1#64)) := by
    refine Steps.step hu ?_ (Steps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have total := ran.trans (Run.setPC (clob := Clob) stepRet)
  refine ⟨_, _, total.steps, by change (out.cost - 0) + 1 ≤ _; omega, ?_, ?_, total.regs, total.mem⟩
  · change u.getReg .x5 &&& ~~~1#64 = _
    rw [ran.regs .x5 (by decide)]
  · simpa only [MachineState.getReg_setPC, ranku] using rankOut

end ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
