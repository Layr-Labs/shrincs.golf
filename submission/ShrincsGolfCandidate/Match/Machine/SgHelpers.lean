import ShrincsGolfCandidate.Match.Machine.SmAll
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.SgNat

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (Raw Readable abc xyz work toNode resRegs resMem memAll maskRegs testW countW flag maskDigits maskFew maskJoin)

/-- The row pass borrows 96 bytes from the owner stack (in the safe upper stack region `≥ VM_HI`). -/
structure Frame where
  sp : Word
  al : sp.toNat % 8 = 0
  lo : VM_HI ≤ sp.toNat
  hi : sp.toNat + 96 ≤ RODATA_LO

variable {e : Frame}

theorem Frame.lo200 (e : Frame) : 0x200000 ≤ e.sp.toNat := by
  have := e.lo; unfold VM_HI at this; omega

theorem Frame.slot (e : Frame) {k : Nat} (hk : k < 96) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at this; omega)]

theorem Frame.slotSafe (e : Frame) {k : Nat} (hk : k + 8 ≤ 96) (h8 : k % 8 = 0) :
    safeAccessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al; have h3 := e.lo
  exact safeAccessValid_of_nat _ 8
    (by rw [e.slot (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
    (by rw [e.slot (by omega)]; omega)
    (Or.inr (by rw [e.slot (by omega)]; omega))

theorem safe8_lo {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_nat _ 8
    (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; unfold VM_LO MEMORY_BYTES at *; omega)
    (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; exact h8)
    (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; unfold VM_LO at hhi ⊢; omega))

/-- Four aligned safe 64-bit loads starting at `ptr`. -/
def SafeReadable (ptr : Word) : Prop :=
  safeAccessValid ptr 8 = true ∧ safeAccessValid (ptr + 8#64) 8 = true ∧
  safeAccessValid (ptr + 16#64) 8 = true ∧ safeAccessValid (ptr + 24#64) 8 = true

abbrev m1cut (off n : Nat) := (VM_CODE_sgMerge1.drop off).take n

theorem m1blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (m1cut off n) pc fuel = some r) (hp : pc = 0x4114#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ VM_CODE_sgMerge1.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg (m1cut off n) pc fuel SymState.init = true := by decide) :
    VmSteps s r.steps r.cycles (r.toState s) :=
  symRun_vm_sound h (by rw [hp]; exact vmCodeAt_sgMerge1.sub off n hl) s hpc ho hcs

abbrev m2cut (off n : Nat) := (VM_CODE_sgMerge2.drop off).take n

theorem m2blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (m2cut off n) pc fuel = some r) (hp : pc = 0x436c#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ VM_CODE_sgMerge2.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg (m2cut off n) pc fuel SymState.init = true := by decide) :
    VmSteps s r.steps r.cycles (r.toState s) :=
  symRun_vm_sound h (by rw [hp]; exact vmCodeAt_sgMerge2.sub off n hl) s hpc ho hcs

private theorem workJoin {s t u : MachineState} (st : RegsPreserved work s t)
    (tu : RegsPreserved work t u) : RegsPreserved work s u :=
  st.trans tu (by decide) (by decide)

shrincs_block redRet := symRun {} (m1cut 30 7) 0x418c#64 20
shrincs_block sr := symRun {} (m1cut 0 30) 0x4114#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x4114#64)
    (h10 : s.getReg .x10 = ptr) (ok : SafeReadable ptr) (mem : Raw s ptr a) :
    ∃ t, VmSteps s 37 55 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have st := m1blk 0 30 sr rfl (by decide) s pc (by
    simp only [Result.obligsSafe, sr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2⟩)
  have st2 := m1blk 30 7 redRet rfl (by decide) (sr.res.toState s) rfl trivial
  refine ⟨_, st.trans st2, ?_, workJoin (resRegs rfl s) (resRegs rfl _), fun _ => rfl, ?_, ?_⟩
  · simp only [Result.toState_pc, Result.toState_getReg, redRet.res, RegFile.get, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, redRet.res, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

shrincs_block redBody := symRun {} (m1cut 4 26) 0x4124#64 40

/-- Enter the same reduction after the copy loop has loaded all four words. -/
theorem redLoaded {s : MachineState} {a : BitVec 256} (pc : s.pc = 0x4124#64)
    (h10 : s.getReg .x10 = wordAt a 0) (h11 : s.getReg .x11 = wordAt a 64)
    (h6 : s.getReg .x6 = wordAt a 128) (h5 : s.getReg .x5 = wordAt a 192) :
    ∃ t, VmSteps s 33 51 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a := by
  have st := m1blk 4 26 redBody rfl (by decide) s pc trivial
  have st2 := m1blk 30 7 redRet rfl (by decide) (redBody.res.toState s) rfl trivial
  refine ⟨_, st.trans st2, rfl, workJoin (resRegs rfl s) (resRegs rfl _), fun _ => rfl, ?_⟩
  simp only [abc, Result.toState_getReg, redRet.res, redBody.res, RegFile.get, E.eval, BinOp.eval,
    BitVec.reduceToNat, Nat.reduceMod, h10, h11, h6, h5]
  rfl

/- A single carry-propagating adder serves all three summands. -/
shrincs_block addBody := symRun {} (m1cut 79 10) 0x4250#64 20
shrincs_block callA := symRun {} (m1cut 48 1) 0x41d4#64 10
shrincs_block callB := symRun {} (m1cut 49 4) 0x41d8#64 10
shrincs_block lane := symRun {} (m1cut 53 3) 0x41e8#64 10
shrincs_block sg1 := symRun {} (m1cut 56 12) 0x41f4#64 20
shrincs_block sg0 := symRun {} (m1cut 75 4) 0x4240#64 10
shrincs_block prod := symRun {} (m1cut 60 8) 0x4204#64 20
shrincs_block callC := symRun {} (m1cut 68 1) 0x4224#64 10
shrincs_block tailPrep := symRun {} (m1cut 69 6) 0x4228#64 10
shrincs_block tailRem := symRun {} (m1cut 29 8) 0x4188#64 20

private theorem addRun {s : MachineState} (pc : s.pc = 0x4250#64) :
    ∃ u, VmSteps s 10 10 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s u ∧ (∀ z, u.getMem z = s.getMem z) ∧
      abc u = plus (abc s) (xyz s) :=
  ⟨_, m1blk 79 10 addBody rfl (by decide) s pc trivial, rfl, resRegs rfl s, resMem rfl s, rfl⟩

private theorem sumsRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x41d4#64) (sp : s.getReg .x2 = e.sp)
    (m24 : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j)
    (ml : s.getMem (e.sp + 32#64) = (rx a).l)
    (mm : s.getMem (e.sp + 40#64) = (rx a).m)
    (mh : s.getMem (e.sp + 48#64) = (rx a).h)
    (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ u, VmSteps s 28 28 u ∧ u.pc = (if j = 1 then 0x41f4#64 else 0x4240#64) ∧
      RegsPreserved work s u ∧ (∀ z, u.getMem z = s.getMem z) ∧ abc u = accum a b := by
  have st := m1blk 48 1 callA rfl (by decide) s pc trivial
  have ar : RegsPreserved work s (callA.res.toState s) := resRegs rfl s
  obtain ⟨u, su, pu, ru, mu, xu⟩ := addRun (s := callA.res.toState s) rfl
  have r1 := workJoin ar ru
  have sp1 := (r1 .x2 (by decide)).trans sp
  change ∀ z, u.getMem z = s.getMem z at mu
  change abc u = plus (abc s) (xyz s) at xu
  have sb := m1blk 49 4 callB rfl (by decide) u (by rw [pu]; change 0x41d8#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligsSafe, callB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp1, and_true]
    exact ⟨e.slotSafe (k := 48) (by decide) (by decide), e.slotSafe (k := 40) (by decide) (by decide),
      e.slotSafe (k := 32) (by decide) (by decide)⟩)
  have br : RegsPreserved work u (callB.res.toState u) := resRegs rfl u
  have by' : xyz (callB.res.toState u) = rx a := by
    simp only [xyz, Result.toState_getReg, callB.res, RegFile.get, E.eval, BinOp.eval, sp1, mu, ml, mm, mh]
  obtain ⟨v, sv, pv, rv, mv, xv⟩ := addRun (s := callB.res.toState u) rfl
  have r2 := workJoin r1 (workJoin br rv)
  have sp2 := (r2 .x2 (by decide)).trans sp
  change ∀ z, v.getMem z = u.getMem z at mv
  have sl := m1blk 53 3 lane rfl (by decide) v (by rw [pv]; change 0x41e8#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligsSafe, lane.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp2, and_true]
    exact e.slotSafe (k := 24) (by decide) (by decide))
  refine ⟨_, (((st.trans su).trans sb).trans sv).trans sl, ?_, workJoin r2 (resRegs rfl v),
    fun z => (mv z).trans (mu z), ?_⟩
  · simp only [Result.toState_pc, lane.res, E.eval, BinOp.eval, CmpOp.eval, sp2, mv, mu, m24]
    clear * - hj; revert j; decide
  · change abc v = _
    rw [xv, by']
    change plus (abc u) _ = _
    rw [xu, hx, hy]
    rfl

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x4224#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, VmSteps s 25 28 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := m1blk 68 1 callC rfl (by decide) s pc trivial
  have cr : RegsPreserved work s (callC.res.toState s) := resRegs rfl s
  obtain ⟨u, su, pu, ru, mu, xu⟩ := addRun (s := callC.res.toState s) rfl
  have r1 := workJoin cr ru
  have sp1 := (r1 .x2 (by decide)).trans sp
  change ∀ z, u.getMem z = s.getMem z at mu
  change abc u = plus (abc s) (xyz s) at xu
  have s2 := m1blk 69 6 tailPrep rfl (by decide) u (by rw [pu]; change 0x4228#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligsSafe, tailPrep.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp1, and_true]
    exact e.slotSafe (k := 8) (by decide) (by decide))
  have r2 : RegsPreserved work u (tailPrep.res.toState u) := resRegs rfl u
  have s3 := m1blk 29 8 tailRem rfl (by decide) (tailPrep.res.toState u) rfl trivial
  refine ⟨_, ((st.trans su).trans s2).trans s3, ?_, workJoin (workJoin r1 r2) (resRegs rfl _),
    fun z => mu z, toNode ?_⟩
  · change u.getMem (u.getReg .x2 + 8#64) &&& ~~~1#64 = _
    rw [sp1, mu]
  · rw [← sm_syn, ← hx, ← hy, ← xu]
    simp only [abc, Result.toState_getReg, tailRem.res, tailPrep.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    rfl

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x41f4#64 else 0x4240#64) (sp : s.getReg .x2 = e.sp)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t, VmSteps s 12 18 t ∧ t.pc = 0x4224#64 ∧ RegsPreserved work s t ∧
      (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    simp only [if_pos h]
    have st := m1blk 56 12 sg1 rfl (by decide) s pc (by
      simp only [Result.obligsSafe, sg1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe (k := 64) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, fun _ => rfl, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg1.res, RegFile.get, E.eval, BinOp.eval, sp, hi]; rfl
  · rename_i h
    simp only [if_neg h]
    have st := m1blk 75 4 sg0 rfl (by decide) s pc (by
      simp only [Result.obligsSafe, sg0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe (k := 56) (by decide) (by decide))
    have sx := m1blk 60 8 prod rfl (by decide) (sg0.res.toState s) rfl trivial
    refine ⟨_, st.trans sx, rfl, workJoin (resRegs rfl s) (resRegs rfl _), fun _ => rfl, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, prod.res, sg0.res, RegFile.get, E.eval, BinOp.eval, sp, lo]; rfl

structure Saved (e : Frame) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x41d4#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t, VmSteps s 65 74 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  obtain ⟨u, st, up, ur, um, ux⟩ := sumsRun hj pc sp mem.lane mem.l mem.m mem.h hx hy
  obtain ⟨v, st2, vp, vr, vm, vx, vy⟩ := gridRun up ((ur _ (by decide)).trans sp)
    ((um _).trans mem.ql) ((um _).trans mem.qm)
  obtain ⟨t, st3, tp, tr, tm, tn⟩ := finalRun vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, ((st.trans st2).trans st3).of_eq rfl rfl, ?_, (ur.trans vr (by decide) (by decide) (c := work)).trans tr (by decide) (by decide),
    fun z => (tm z).trans ((vm z).trans (um z)), tn⟩
  rw [tp, vm, um]

abbrev rowMaskRegs := Reg.x26 :: maskRegs

private theorem rowMaskJoin {s t u : MachineState} (st : RegsPreserved rowMaskRegs s t)
    (tu : RegsPreserved rowMaskRegs t u) : RegsPreserved rowMaskRegs s u :=
  st.trans tu (by decide) (by decide)

private theorem countDigits :
    ∀ t : Fin 512, testW (BitVec.ofNat 64 t.val) 192#64 +
      testW (BitVec.ofNat 64 t.val &&& 63#64) 24#64 = countW (BitVec.ofNat 64 t.val) := by
  decide +kernel

shrincs_block ma1 := symRun {} (m2cut 17 3) 0x43b0#64 10
shrincs_block ma2 := symRun {} (m2cut 20 5) 0x43bc#64 10
shrincs_block ma3 := symRun {} (m2cut 25 4) 0x43d0#64 10
shrincs_block ma4 := symRun {} (m2cut 28 1) 0x43dc#64 10

theorem maskTail {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x43bc#64)
    (v5 : v.getReg .x20 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 9 ∧ VmSteps v n n z ∧ z.pc = 0x43e0#64 ∧ RegsPreserved rowMaskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x26 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := m2blk 20 5 ma2 rfl (by decide) v vp trivial
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved rowMaskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x43d0#64 else 0x43dc#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w5 : w.getReg .x20 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact countDigits ⟨t, ht⟩
  clear_value w
  split at wp
  · rename_i h
    have sl := m2blk 25 4 ma3 rfl (by decide) w wp trivial
    refine ⟨_, 9, by decide, st2.trans sl, rfl, rowMaskJoin wr (resRegs rfl w),
      fun z => wm z, ?_⟩
    simp only [Result.toState_getReg, ma3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
    exact (maskDigits t ht).2
  · rename_i h
    have sl := m2blk 28 1 ma4 rfl (by decide) w wp trivial
    refine ⟨_, 6, by decide, st2.trans sl, rfl, rowMaskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    have h2 : smRest r = 2 := by unfold smRest at *; omega
    simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
    exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x43b0#64)
    (u5 : u.getReg .x20 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 12 ∧ VmSteps u n n z ∧ z.pc = 0x43e0#64 ∧ RegsPreserved rowMaskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x26 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := m2blk 17 3 ma1 rfl (by decide) u up trivial
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved rowMaskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
  have vp : v.pc = if smRest r < 2 then 0x43e0#64 else 0x43bc#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    refine ⟨v, 3, by decide, st1, vp, vr, vm, ?_⟩
    rw [decide_eq_true (maskFew t _ few)]
    simp only [hv, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr few; revert r; decide +kernel
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4) := by
    simp only [hv, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v5 : v.getReg .x20 = BitVec.ofNat 64 t := u5
  clear_value v
  obtain ⟨z, n, hn, st, zp, zr, zm, z5⟩ := maskTail hr ht vp v5 v6 few
  exact ⟨z, 3 + n, by omega, st1.trans st, zp, rowMaskJoin vr zr, fun a => (zm a).trans (vm a), z5⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow
