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
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (Raw Readable abc xyz work toNode resRegs resMem memAll maskRegs testW countW flag maskDigits maskFew maskJoin)

/-- The row pass borrows 96 bytes from the owner stack. -/
structure Frame where
  sp : Word
  al : sp.toNat % 8 = 0
  lo : 0x200000 ≤ sp.toNat
  hi : sp.toNat + 96 ≤ RODATA_LO

variable {e : Frame}

theorem Frame.slot (e : Frame) {k : Nat} (hk : k < 96) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at this; omega)]

theorem Frame.slotOk (e : Frame) {k : Nat} (hk : k + 8 ≤ 96) (h8 : k % 8 = 0) : accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al
  exact accessValid_of_nat _ 8 (by rw [e.slot (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [e.slot (by omega)]; omega)

abbrev scut (off n : Nat) := (NAT_CODE_sg_sm.drop off).take n

theorem sblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (scut off n) pc fuel = some r) (hp : pc = NAT_PC_sg_sm + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_sg_sm.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_NAT_sg_sm off n hl) s hpc ho

shrincs_block sr := symRun {} (scut 22 36) 0x33bc#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x33bc#64)
    (h10 : s.getReg .x10 = ptr) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, Steps emuSignImage s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have st := sblk 22 36 sr rfl (by decide) s pc (by
    simp only [Result.obligs, sr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ok)
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

shrincs_block sadd   := symRun {} (scut 98 10) 0x34ec#64 20
shrincs_block srtail := symRun {} (scut 51 7)  0x3430#64 20
shrincs_block sf_pre := symRun {} (scut 91 1)  0x34d0#64 8
shrincs_block sf_mid := symRun {} (scut 92 6)  0x34d4#64 16
shrincs_block sa1    := symRun {} (scut 69 1)  0x3478#64 8
shrincs_block sa2    := symRun {} (scut 70 4)  0x347c#64 12
shrincs_block sa3    := symRun {} (scut 74 6)  0x348c#64 16
shrincs_block sg1_ov := symRun {} (scut 80 3)  0x34a4#64 12
shrincs_block sg_com := symRun {} (scut 83 8)  0x34b0#64 16

theorem add192Run {s : MachineState} (pc : s.pc = 0x34ec#64) :
    ∃ t, Steps emuSignImage s 10 10 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      abc t = plus (abc s) (xyz s) ∧ xyz t = xyz s := by
  have st := sblk 98 10 sadd rfl (by decide) s pc (by simp [Result.obligs, sadd.res, Oblig.all])
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, rfl⟩
  · simp only [Result.toState_pc, sadd.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  · simp only [abc, xyz, plus, carry, Result.toState_getReg, sadd.res, RegFile.get, E.eval,
      BinOp.eval, CmpOp.eval]
    rfl

private theorem workJoin {i k l : MachineState} (a : RegsPreserved work i k) (b : RegsPreserved work k l) :
    RegsPreserved work i l := a.trans b (by decide) (by decide)

theorem redTailRun {s : MachineState} (pc : s.pc = 0x3430#64) (h7 : s.getReg .x7 = 135#64) :
    ∃ t, Steps emuSignImage s 7 10 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      abc t = finish (s.getReg .x10) (s.getReg .x11) (rem (s.getReg .x12)) := by
  have st := sblk 51 7 srtail rfl (by decide) s pc (by simp [Result.obligs, srtail.res, Oblig.all])
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_⟩
  · simp only [Result.toState_pc, srtail.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  · simp only [abc, finish, rem, Result.toState_getReg, srtail.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h7]

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x34d0#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, Steps emuSignImage s 24 27 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 91 1 sf_pre rfl (by decide) s pc (by simp [Result.obligs, sf_pre.res, Oblig.all])
  set u1 := sf_pre.res.toState s with hu1
  have ur1 : RegsPreserved work s u1 := resRegs (clob := work) rfl s
  have um1 : ∀ z, u1.getMem z = s.getMem z := resMem rfl s
  obtain ⟨u2, st2, up2, ur2, um2, ux2, _⟩ := add192Run (s := u1) rfl
  have up2' : u2.pc = 0x34d4#64 := by
    rw [up2]; simp only [hu1, Result.toState_getReg, sf_pre.res, RegFile.get, E.eval]; decide
  have ux2' : abc u2 = plus (abc s) (xyz s) := by
    rw [ux2]; simp only [hu1, abc, xyz, Result.toState_getReg, sf_pre.res, RegFile.get, E.eval]
  have u2_sp : u2.getReg .x2 = e.sp := (ur2 .x2 (by decide)).trans ((ur1 .x2 (by decide)).trans sp)
  have st3 := sblk 92 6 sf_mid rfl (by decide) u2 up2' (by
    simp only [Result.obligs, sf_mid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_sp, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  set u3 := sf_mid.res.toState u2 with hu3
  have ur3 : RegsPreserved work u2 u3 := resRegs (clob := work) rfl u2
  have um3 : ∀ z, u3.getMem z = u2.getMem z := resMem rfl u2
  have u3_7 : u3.getReg .x7 = 135#64 := rfl
  obtain ⟨t, st4, tp, tr, tm, t_abc⟩ := redTailRun (s := u3) rfl u3_7
  refine ⟨t, ((st1.trans st2).trans st3).trans st4, ?_,
    workJoin (workJoin (workJoin ur1 ur2) ur3) tr,
    fun z => (tm z).trans ((um3 z).trans ((um2 z).trans (um1 z))), toNode ?_⟩
  · rw [tp]
    simp only [hu3, Result.toState_getReg, sf_mid.res, RegFile.get, E.eval, u2_sp, um2, um1]
    rfl
  · rw [t_abc, ← sm_syn, ← hx, ← hy, ← ux2']
    simp only [hu3, abc, reduce, finish, Result.toState_getReg, sf_mid.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x348c#64) (sp : s.getReg .x2 = e.sp)
    (lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t k c, k ≤ 17 ∧ c ≤ 26 ∧ k ≤ c ∧ Steps emuSignImage s k c t ∧ t.pc = 0x34d0#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  have st3 := sblk 74 6 sa3 rfl (by decide) s pc (by
    simp only [Result.obligs, sa3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
    exact ⟨e.slotOk (k := 56) (by decide) (by decide), e.slotOk (k := 24) (by decide) (by decide)⟩)
  set u := sa3.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs (clob := work) rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  by_cases h1 : j = 1
  · subst h1
    have up : u.pc = 0x34a4#64 := by
      simp only [hu, Result.toState_pc, sa3.res, E.eval, BinOp.eval, CmpOp.eval, sp, lane]
      rfl
    have u_sp : u.getReg .x2 = e.sp := (ur .x2 (by decide)).trans sp
    have st_ov := sblk 80 3 sg1_ov rfl (by decide) u up (by
      simp only [Result.obligs, sg1_ov.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u_sp, and_true]
      exact e.slotOk (k := 64) (by decide) (by decide))
    set v := sg1_ov.res.toState u with hv
    have vr : RegsPreserved work u v := resRegs (clob := work) rfl u
    have vm : ∀ z, v.getMem z = u.getMem z := resMem rfl u
    have st_com := sblk 83 8 sg_com rfl (by decide) v rfl (by simp [Result.obligs, sg_com.res, Oblig.all])
    set t := sg_com.res.toState v with ht
    refine ⟨t, 17, 26, by decide, by decide, by decide, (st3.trans st_ov).trans st_com, rfl,
      workJoin (workJoin ur vr) (resRegs (clob := work) rfl v),
      fun z => (resMem (r := sg_com.res) rfl v z).trans ((vm z).trans (um z)), rfl, ?_⟩
    have u_hi : u.getMem (e.sp + 64#64) = (rq a).m := (um _).trans hi
    rw [offset, if_pos rfl]
    simp only [ht, hv, xyz, Result.toState_getReg, sg_com.res, sg1_ov.res, RegFile.get,
      E.eval, BinOp.eval, u_sp, u_hi]
    have u_7 : u.getReg .x7 = 135#64 := by
      simp only [hu, Result.toState_getReg, sa3.res, RegFile.get, E.eval]
    rw [u_7]
    rfl
  · have up : u.pc = 0x34b0#64 := by
      simp only [hu, Result.toState_pc, sa3.res, E.eval, BinOp.eval, CmpOp.eval, sp, lane]
      clear * - hj h1; revert j; decide
    have st_com := sblk 83 8 sg_com rfl (by decide) u up (by simp [Result.obligs, sg_com.res, Oblig.all])
    set t := sg_com.res.toState u with ht
    refine ⟨t, 14, 20, by decide, by decide, by decide, st3.trans st_com, rfl,
      workJoin ur (resRegs (clob := work) rfl u),
      fun z => (resMem (r := sg_com.res) rfl u z).trans (um z), rfl, ?_⟩
    rw [offset, if_neg h1]
    simp only [ht, hu, xyz, scaled, Result.toState_getReg, sg_com.res, sa3.res,
      RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, sp, lo]
    rfl

structure Saved (e : Frame) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x3478#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t k c, k ≤ 66 ∧ c ≤ 78 ∧ k ≤ c ∧ Steps emuSignImage s k c t ∧
      t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 69 1 sa1 rfl (by decide) s pc (by simp [Result.obligs, sa1.res, Oblig.all])
  set u1 := sa1.res.toState s with hu1
  have ur1 : RegsPreserved work s u1 := resRegs (clob := work) rfl s
  have um1 : ∀ z, u1.getMem z = s.getMem z := resMem rfl s
  obtain ⟨u2, st2, up2, ur2, um2, ux2, uy2⟩ := add192Run (s := u1) rfl
  have up2' : u2.pc = 0x347c#64 := by
    rw [up2]; simp only [hu1, Result.toState_getReg, sa1.res, RegFile.get, E.eval]; decide
  have u2_sp : u2.getReg .x2 = e.sp := (ur2 .x2 (by decide)).trans ((ur1 .x2 (by decide)).trans sp)
  have st3 := sblk 70 4 sa2 rfl (by decide) u2 up2' (by
    simp only [Result.obligs, sa2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_sp, and_true]
    exact ⟨e.slotOk (k := 48) (by decide) (by decide), e.slotOk (k := 40) (by decide) (by decide),
      e.slotOk (k := 32) (by decide) (by decide)⟩)
  set u3 := sa2.res.toState u2 with hu3
  have ur3 : RegsPreserved work u2 u3 := resRegs (clob := work) rfl u2
  have um3 : ∀ z, u3.getMem z = u2.getMem z := resMem rfl u2
  obtain ⟨u4, st4, up4, ur4, um4, ux4, _⟩ := add192Run (s := u3) rfl
  have up4' : u4.pc = 0x348c#64 := by
    rw [up4]; simp only [hu3, Result.toState_getReg, sa2.res, RegFile.get, E.eval]; decide
  have ux_accum : abc u4 = accum a b := by
    have z : (xyz s).h = 0 := by rw [hy]; rfl
    change s.getReg .x15 = 0#64 at z
    have h15 : u1.getReg .x15 = 0#64 := z
    have hx1 : abc u2 = plus (rx b) (rq b) := by
      rw [ux2, ← hx, ← hy]
      simp only [hu1, abc, xyz, Result.toState_getReg, sa1.res, RegFile.get, E.eval]
    rw [accum, ← hx1, ux4]
    simp only [hu3, abc, xyz, plus, carry, Result.toState_getReg, sa2.res, RegFile.get, E.eval,
      BinOp.eval, u2_sp, um2, um1, mem.l, mem.m, mem.h]
    rfl
  have u4_sp : u4.getReg .x2 = e.sp := (ur4 .x2 (by decide)).trans ((ur3 .x2 (by decide)).trans u2_sp)
  have um14 : ∀ z, u4.getMem z = s.getMem z := fun z => (um4 z).trans ((um3 z).trans ((um2 z).trans (um1 z)))
  obtain ⟨v, k_g, c_g, hk_g, hc_g, hkc_g, st5, vp, vr, vm, vx, vy⟩ :=
    gridRun hj up4' u4_sp ((um14 _).trans mem.lane) ((um14 _).trans mem.ql) ((um14 _).trans mem.qm)
  obtain ⟨t, st6, tp, tr, tm, tn⟩ :=
    finalRun vp ((vr .x2 (by decide)).trans u4_sp) (vx.trans ux_accum) vy
  refine ⟨t, 49 + k_g, 52 + c_g, by omega, by omega, by omega,
    (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).of_eq
      (by show sa1.res.steps + 10 + sa2.res.steps + 10 + k_g + 24 = 49 + k_g
          rw [show sa1.res.steps = 1 from rfl, show sa2.res.steps = 4 from rfl]; omega)
      (by show sa1.res.cycles + 10 + sa2.res.cycles + 10 + c_g + 27 = 52 + c_g
          rw [show sa1.res.cycles = 1 from rfl, show sa2.res.cycles = 4 from rfl]; omega), ?_,
    workJoin (workJoin (workJoin (workJoin ur1 ur2) ur3) ur4) (workJoin vr tr),
    fun z => (tm z).trans ((vm z).trans (um14 z)), tn⟩
  rw [tp, vm, um14]

shrincs_block ma0 := symRun {} (scut 0 3) 0x3364#64 40
shrincs_block ma1 := symRun {} (scut 3 3) 0x3370#64 40
shrincs_block ma2 := symRun {} (scut 6 7) 0x337c#64 40
shrincs_block ma3 := symRun {} (scut 13 5) 0x3398#64 40
shrincs_block ma4 := symRun {} (scut 16 2) 0x33a4#64 40
shrincs_block ma5 := symRun {} (scut 18 2) 0x33ac#64 40
shrincs_block ma6 := symRun {} (scut 20 2) 0x33b4#64 40

theorem maskTail {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x337c#64) (v1 : v.getReg .x1 = 0x3550#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 12 ∧ Steps emuSignImage v n n z ∧ z.pc = 0x3550#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := sblk 6 7 ma2 rfl (by decide) v vp (by simp [Result.obligs, ma2.res, Oblig.all])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved maskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x3398#64 else 0x33a4#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w1 := (wr .x1 (by decide)).trans v1
  have w5 : w.getReg .x5 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]; rfl
  clear_value w
  split at wp
  · rename_i h
    have sl := sblk 13 5 ma3 rfl (by decide) w wp (by simp [Result.obligs, ma3.res, Oblig.all])
    refine ⟨_, 12, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma3.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma3.res, E.eval, BinOp.eval, w1]; rfl
    · simp only [Result.toState_getReg, ma3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := sblk 16 2 ma4 rfl (by decide) w wp (by simp [Result.obligs, ma4.res, Oblig.all])
    refine ⟨_, 9, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w1]; rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x3370#64) (u1 : u.getReg .x1 = 0x3550#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 15 ∧ Steps emuSignImage u n n z ∧ z.pc = 0x3550#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblk 3 3 ma1 rfl (by decide) u up (by simp [Result.obligs, ma1.res, Oblig.all])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x33ac#64 else 0x337c#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v1 := (vr .x1 (by decide)).trans u1
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have sy := sblk 18 2 ma5 rfl (by decide) v vp (by simp [Result.obligs, ma5.res, Oblig.all])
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
    (pc : s.pc = 0x3364#64) (ra : s.getReg .x1 = 0x3550#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 18 ∧ Steps emuSignImage s n n z ∧ z.pc = 0x3550#64 ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblk 0 3 ma0 rfl (by decide) s pc (by simp [Result.obligs, ma0.res, Oblig.all])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x3370#64 else 0x33b4#64 := by
    simp only [hu, Result.toState_pc, ma0.res, E.eval, BinOp.eval, CmpOp.eval, x6]
    clear * - hr; revert r; decide +kernel
  have u1 := (ur .x1 (by decide)).trans ra
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    rw [if_neg mid] at up
    have sn := sblk 20 2 ma6 rfl (by decide) u up (by simp [Result.obligs, ma6.res, Oblig.all])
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
