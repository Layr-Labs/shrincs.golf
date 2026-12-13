import ShrincsGolfCandidate.Match.Machine.SmAll
import ShrincsGolfCandidate.Match.Machine.SgVmSpec
import ShrincsGolfCandidate.Match.Machine.HybridSafe

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (Raw Readable abc xyz work toNode resRegs resMem memAll maskRegs testW countW flag maskDigits maskFew maskJoin)

/-- The row pass borrows 96 bytes from the owner stack (above `VM_HI = 0xfe0000`). -/
structure Frame where
  sp : Word
  al : sp.toNat % 8 = 0
  lo : 0xfe0000 ≤ sp.toNat
  hi : sp.toNat + 96 ≤ RODATA_LO

variable {e : Frame}

theorem Frame.slot (e : Frame) {k : Nat} (hk : k < 96) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at this; omega)]

theorem Frame.slotOk (e : Frame) {k : Nat} (hk : k + 8 ≤ 96) (h8 : k % 8 = 0) : accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al
  exact accessValid_of_nat _ 8 (by rw [e.slot (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [e.slot (by omega)]; omega)

theorem Frame.slotSafe (e : Frame) {k : Nat} (hk : k + 8 ≤ 96) (h8 : k % 8 = 0) :
    safeAccessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  unfold safeAccessValid
  simp only [Bool.and_eq_true, safeWordBool_iff]
  exact ⟨e.slotOk hk h8, Or.inr (by rw [e.slot (by omega)]; have := e.lo; unfold VM_HI; omega)⟩

abbrev scut (off n : Nat) := (CODE_SG_sm.drop off).take n

theorem sblkCold (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (scut off n) pc fuel = some r) (hp : pc = SG_PC_sm + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_SG_sm.length) (hc : coldRangeBool pc n = true)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg (scut off n) pc fuel SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (by rw [hp]; exact CodeAt.sub codeAt_SG_sm off n hl)
    (fun j hj => coldRangeBool_spec hc j (lt_of_lt_of_le hj (by simp [scut]))) s hpc ho hcs

shrincs_block sr := symRun {} (scut 22 36) 0x41b0#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x41b0#64)
    (h10 : s.getReg .x10 = ptr) (low : ptr.toNat < 0x100000) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, ColdSteps s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have hsf : ∀ k < 32, accessValid (ptr + BitVec.ofNat 64 k) 8 = true → safeAccessValid (ptr + BitVec.ofNat 64 k) 8 = true := fun k hk hav => by
    unfold safeAccessValid; simp only [Bool.and_eq_true, safeWordBool_iff]
    exact ⟨hav, Or.inl (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)⟩
  have hsf0 : safeAccessValid ptr 8 = true := by
    unfold safeAccessValid; simp only [Bool.and_eq_true, safeWordBool_iff]
    exact ⟨ok.1, Or.inl (by unfold VM_LO; omega)⟩
  have st := sblkCold 22 36 sr rfl (by decide) (by decide +kernel) s pc (by
    simp only [Result.obligsSafe, sr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ⟨hsf0, hsf 8 (by decide) ok.2.1, hsf 16 (by decide) ok.2.2.1, hsf 24 (by decide) ok.2.2.2⟩)
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

shrincs_block sa := symRun {} (scut 69 23) 0x426c#64 40
shrincs_block sg0 := symRun {} (scut 92 10) 0x42c8#64 40
shrincs_block sg1 := symRun {} (scut 102 10) 0x42f0#64 40
shrincs_block sf := symRun {} (scut 112 21) 0x4318#64 40

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x4318#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, ColdSteps s 21 24 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkCold 112 21 sf rfl (by decide) (by decide +kernel) s pc (by
    simp only [Result.obligsSafe, sf.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
    exact e.slotSafe (k := 8) (by decide) (by decide))
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, toNode ?_⟩
  · simp only [Result.toState_pc, sf.res, E.eval, BinOp.eval, sp, BitVec.add_zero]; rfl
  rw [← sm_syn, ← hx, ← hy]
  simp only [abc, xyz, Result.toState_getReg, sf.res, RegFile.get, E.eval, BinOp.eval,
    BitVec.reduceToNat, Nat.reduceMod]
  rfl

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x42f0#64 else 0x42c8#64) (sp : s.getReg .x2 = e.sp)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t, ColdSteps s 10 16 t ∧ t.pc = 0x4318#64 ∧ RegsPreserved work s t ∧
      (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    rw [if_pos h]
    have st := sblkCold 102 10 sg1 rfl (by decide) (by decide +kernel) s pc (by
      simp only [Result.obligsSafe, sg1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe (k := 64) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg1.res, RegFile.get, E.eval, BinOp.eval, sp, hi]; rfl
  · rename_i h
    rw [if_neg h]
    have st := sblkCold 92 10 sg0 rfl (by decide) (by decide +kernel) s pc (by
      simp only [Result.obligsSafe, sg0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe (k := 56) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg0.res, RegFile.get, E.eval, BinOp.eval, sp, lo]; rfl

structure Saved (e : Frame) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x426c#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t, ColdSteps s 54 63 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkCold 69 23 sa rfl (by decide) (by decide +kernel) s pc (by
    simp only [Result.obligsSafe, sa.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
    exact ⟨e.slotSafe (k := 24) (by decide) (by decide), e.slotSafe (k := 48) (by decide) (by decide),
      e.slotSafe (k := 40) (by decide) (by decide), e.slotSafe (k := 32) (by decide) (by decide)⟩)
  set u := sa.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have up : u.pc = if j = 1 then 0x42f0#64 else 0x42c8#64 := by
    simp only [hu, Result.toState_pc, sa.res, E.eval, BinOp.eval, CmpOp.eval, sp, mem.lane]
    clear * - hj; revert j; decide
  have ux : abc u = accum a b := by
    have z : (xyz s).h = 0 := by rw [hy]; rfl
    change s.getReg .x15 = 0#64 at z
    rw [accum, ← hx, ← hy]
    simp only [hu, abc, xyz, Result.toState_getReg, sa.res, RegFile.get, E.eval, BinOp.eval, sp,
      mem.l, mem.m, mem.h, plus, z, BitVec.add_zero]
    rfl
  clear_value u
  obtain ⟨v, st2, vp, vr, vm, vx, vy⟩ := gridRun up ((ur _ (by decide)).trans sp)
    ((um _).trans mem.ql) ((um _).trans mem.qm)
  obtain ⟨t, st3, tp, tr, tm, tn⟩ := finalRun vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, (st.trans st2).trans st3, ?_, (ur.trans vr (by decide) (by decide) (c := work)).trans tr (by decide) (by decide),
    fun z => (tm z).trans ((vm z).trans (um z)), tn⟩
  rw [tp, vm, um]

shrincs_block ma0 := symRun {} (scut 0 3) 0x4158#64 40
shrincs_block ma1 := symRun {} (scut 3 3) 0x4164#64 40
shrincs_block ma2 := symRun {} (scut 6 7) 0x4170#64 40
shrincs_block ma3 := symRun {} (scut 13 5) 0x418c#64 40
shrincs_block ma4 := symRun {} (scut 16 2) 0x4198#64 40
shrincs_block ma5 := symRun {} (scut 18 2) 0x41a0#64 40
shrincs_block ma6 := symRun {} (scut 20 2) 0x41a8#64 40

theorem maskTail {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x4170#64) (v1 : v.getReg .x1 = 0x43a8#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 12 ∧ ColdSteps v n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := sblkCold 6 7 ma2 rfl (by decide) (by decide +kernel) v vp (by simp [Result.obligsSafe, ma2.res, Oblig.allSafe])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved maskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x418c#64 else 0x4198#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w1 := (wr .x1 (by decide)).trans v1
  have w5 : w.getReg .x5 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]; rfl
  clear_value w
  split at wp
  · rename_i h
    have sl := sblkCold 13 5 ma3 rfl (by decide) (by decide +kernel) w wp (by simp [Result.obligsSafe, ma3.res, Oblig.allSafe])
    refine ⟨_, 12, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma3.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma3.res, E.eval, BinOp.eval, w1]; rfl
    · simp only [Result.toState_getReg, ma3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := sblkCold 16 2 ma4 rfl (by decide) (by decide +kernel) w wp (by simp [Result.obligsSafe, ma4.res, Oblig.allSafe])
    refine ⟨_, 9, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w1]; rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x4164#64) (u1 : u.getReg .x1 = 0x43a8#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 15 ∧ ColdSteps u n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblkCold 3 3 ma1 rfl (by decide) (by decide +kernel) u up (by simp [Result.obligsSafe, ma1.res, Oblig.allSafe])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x41a0#64 else 0x4170#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v1 := (vr .x1 (by decide)).trans u1
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have sy := sblkCold 18 2 ma5 rfl (by decide) (by decide +kernel) v vp (by simp [Result.obligsSafe, ma5.res, Oblig.allSafe])
    refine ⟨_, 5, by decide, st1.trans sy, ?_, maskJoin vr (resRegs rfl v),
      fun z => (resMem (r := ma5.res) rfl v z).trans (vm z), ?_⟩
    · simp only [Result.toState_pc, ma5.res, E.eval, BinOp.eval, v1]; rfl
    · rw [decide_eq_true (maskFew t _ few)]; rfl
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4) := by
    simp only [hv, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v5 : v.getReg .x5 = BitVec.ofNat 64 t := u5
  clear_value v
  obtain ⟨z,n,hn,st,zp,zr,zm,z5⟩ := maskTail hr ht vp v1 v5 v6 few
  exact ⟨z,3+n,by omega,st1.trans st,zp,maskJoin vr zr,fun a => (zm a).trans (vm a),z5⟩

theorem maskRun {s : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (pc : s.pc = 0x4158#64) (ra : s.getReg .x1 = 0x43a8#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 18 ∧ ColdSteps s n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblkCold 0 3 ma0 rfl (by decide) (by decide +kernel) s pc (by simp [Result.obligsSafe, ma0.res, Oblig.allSafe])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x4164#64 else 0x41a8#64 := by
    simp only [hu, Result.toState_pc, ma0.res, E.eval, BinOp.eval, CmpOp.eval, x6]
    clear * - hr; revert r; decide +kernel
  have u1 := (ur .x1 (by decide)).trans ra
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    rw [if_neg mid] at up
    have sn := sblkCold 20 2 ma6 rfl (by decide) (by decide +kernel) u up (by simp [Result.obligsSafe, ma6.res, Oblig.allSafe])
    refine ⟨_, 5, by decide, st.trans sn, ?_, maskJoin ur (resRegs rfl u), fun z => (resMem (r := ma6.res) rfl u z).trans (um z), ?_⟩
    · simp only [Result.toState_pc, ma6.res, E.eval, BinOp.eval, u1]; rfl
    · rw [show smMasked r t = false from Bool.eq_false_iff.mpr (fun h => mid (smMasked_round h))]
      rfl
  rw [if_pos mid] at up
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2) := by
    simp only [hu, Result.toState_getReg, ma0.res, RegFile.get, E.eval, BinOp.eval, x6]
    rw [show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2^64-2) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have u5 : u.getReg .x5 = BitVec.ofNat 64 t := x5 mid.1 mid.2
  clear_value u
  obtain ⟨z,n,hn,st1,zp,zr,zm,z5⟩ := maskMid hr ht up u1 u5 u6
  refine ⟨z,3+n,by omega,st.trans st1,zp,maskJoin ur zr,fun a => (zm a).trans (um a),?_⟩
  rw [show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, mid.1, mid.2]]; exact z5

end ShrincsGolfCandidate.S2769.Machine.SgRow
