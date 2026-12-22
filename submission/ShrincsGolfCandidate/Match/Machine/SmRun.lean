-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): the adds run as calls to one copy (`addBlk`, `addRun`); `accumRun` 60/69, `finalRun` 23/26
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel
import ShrincsGolfCandidate.Match.Machine.SmSyn

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

abbrev scut (off n : Nat) := (Survive.CODE_sm.drop off).take n

theorem sblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (scut off n) pc fuel = some r) (hp : pc = Survive.VF_PC_sm + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ Survive.CODE_sm.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub Survive.codeAt_VF_sm off n hl) s hpc ho

def abc (s : MachineState) : Trio := ⟨s.getReg .x10, s.getReg .x11, s.getReg .x12⟩
def xyz (s : MachineState) : Trio := ⟨s.getReg .x13, s.getReg .x14, s.getReg .x15⟩

theorem toNode {s : MachineState} {n : Node} (h : abc s = limbs n) : NodeRegs s .x10 .x11 .x12 n :=
  ⟨congrArg Trio.l h, congrArg Trio.m h, congrArg Trio.h h⟩

def work : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15]

structure Raw (s : MachineState) (ptr : Word) (a : BitVec 256) : Prop where
  w0 : s.getMem ptr = wordAt a 0
  w1 : s.getMem (ptr + 8#64) = wordAt a 64
  w2 : s.getMem (ptr + 16#64) = wordAt a 128
  w3 : s.getMem (ptr + 24#64) = wordAt a 192

def Readable (ptr : Word) : Prop :=
  accessValid ptr 8 = true ∧ accessValid (ptr + 8#64) 8 = true ∧
  accessValid (ptr + 16#64) 8 = true ∧ accessValid (ptr + 24#64) 8 = true

shrincs_block sr := symRun {} (scut 16 36) 0x1d38#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x1d38#64)
    (h10 : s.getReg .x10 = ptr) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, Steps Survive.verifyImage s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have st := sblk 16 36 sr rfl (by decide) s pc (by
    simp only [Result.obligs, sr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ok)
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

/-! Yukon #8 + P3v: the three 192-bit adds call `addBlk` at 0x1ea0, the two grid multiply-shift
branches share `sgJoin` at 0x1e60, and the final reduction tail jumps to `redTail` at 0x1ddc. -/
shrincs_block redTail := symRun {} (scut 45 7) 0x1dac#64 40
shrincs_block addBlk := symRun {} (scut 94 9) 0x1e70#64 40
shrincs_block sa1 := symRun {} (scut 63 1) 0x1df4#64 40
shrincs_block sa2 := symRun {} (scut 64 5) 0x1df8#64 40
shrincs_block sa3 := symRun {} (scut 69 6) 0x1e0c#64 40
shrincs_block sg1 := symRun {} (scut 75 3) 0x1e24#64 40
shrincs_block sgJoin := symRun {} (scut 78 8) 0x1e30#64 40
shrincs_block sf1 := symRun {} (scut 86 2) 0x1e50#64 40
shrincs_block sf2 := symRun {} (scut 88 6) 0x1e58#64 40

def addC (x y : Trio) : Trio :=
  ⟨x.l + y.l, x.m + y.m + carry x.l y.l, x.h + carry x.m y.m + carry (x.m + y.m) (carry x.l y.l)⟩

theorem plus_addC (x y : Trio) : plus x y = addC ⟨x.l, x.m, x.h + y.h⟩ y := rfl

theorem addEff (u : MachineState) :
    abc (addBlk.res.toState u) = addC (abc u) (xyz u) ∧ xyz (addBlk.res.toState u) = xyz u := by
  constructor <;> simp only [abc, xyz, addC, carry, Result.toState_getReg, addBlk.res, RegFile.get, E.eval,
    BinOp.eval] <;> rfl

theorem sa1Eff (u : MachineState) :
    abc (sa1.res.toState u) = abc u ∧ xyz (sa1.res.toState u) = xyz u := by
  constructor <;> simp only [abc, xyz, Result.toState_getReg, sa1.res, RegFile.get, E.eval] <;> rfl

theorem sa2Eff (u : MachineState) :
    abc (sa2.res.toState u) = ⟨(abc u).l, (abc u).m, (abc u).h + u.getMem (u.getReg .x2 + 48#64)⟩ ∧
    xyz (sa2.res.toState u) = ⟨u.getMem (u.getReg .x2 + 32#64), u.getMem (u.getReg .x2 + 40#64),
      u.getMem (u.getReg .x2 + 48#64)⟩ := by
  constructor <;> simp only [abc, xyz, Result.toState_getReg, sa2.res, RegFile.get, E.eval, BinOp.eval] <;> rfl

theorem sa3Eff (u : MachineState) : abc (sa3.res.toState u) = abc u := by
  simp only [abc, Result.toState_getReg, sa3.res, RegFile.get, E.eval] <;> rfl

theorem sf1Eff (u : MachineState) :
    abc (sf1.res.toState u) = ⟨(abc u).l, (abc u).m, (abc u).h + (xyz u).h⟩ ∧ xyz (sf1.res.toState u) = xyz u := by
  constructor <;> simp only [abc, xyz, Result.toState_getReg, sf1.res, RegFile.get, E.eval, BinOp.eval] <;> rfl

theorem sf2RedEff (u : MachineState) : abc (redTail.res.toState (sf2.res.toState u)) = reduce (abc u) := by
  simp only [abc, Result.toState_getReg, redTail.res, sf2.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
    Nat.reduceMod] <;> rfl

theorem addRun {s : MachineState} (pc : s.pc = 0x1e70#64) :
    Steps Survive.verifyImage s 9 9 (addBlk.res.toState s) :=
  sblk 94 9 addBlk rfl (by decide) s pc (by simp [Result.obligs, addBlk.res, Oblig.all])

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x1e50#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, Steps Survive.verifyImage s 24 27 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 86 2 sf1 rfl (by decide) s pc (by simp [Result.obligs, sf1.res, Oblig.all])
  set u := sf1.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have up : u.pc = 0x1e70#64 := by simp only [hu, Result.toState_pc, sf1.res, E.eval] <;> rfl
  have st2 := addRun up
  set v := addBlk.res.toState u with hv
  have vr : RegsPreserved work u v := resRegs rfl u
  have vm : ∀ z, v.getMem z = u.getMem z := resMem rfl u
  have vp : v.pc = 0x1e58#64 := by
    simp only [hv, hu, Result.toState_pc, Result.toState_getReg, addBlk.res, sf1.res, E.eval, BinOp.eval,
      RegFile.get] <;> rfl
  have v2 : v.getReg .x2 = e.sp := (vr _ (by decide)).trans ((ur _ (by decide)).trans sp)
  have st3 := sblk 88 6 sf2 rfl (by decide) v vp (by
    simp only [Result.obligs, sf2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  set w := sf2.res.toState v with hw
  have wr : RegsPreserved work v w := resRegs rfl v
  have wm : ∀ z, w.getMem z = v.getMem z := resMem rfl v
  have wp : w.pc = 0x1dac#64 := rfl
  have st4 := sblk 45 7 redTail rfl (by decide) w wp (by simp [Result.obligs, redTail.res, Oblig.all])
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  refine ⟨_, ((st1.trans st2).trans st3).trans st4, ?_,
    join (join (join ur vr) wr) (resRegs rfl w),
    fun z => (resMem rfl w z).trans ((wm z).trans ((vm z).trans (um z))), toNode ?_⟩
  · simp only [Result.toState_pc, redTail.res, hw, Result.toState_getReg, sf2.res, RegFile.get, E.eval,
      BinOp.eval, v2, BitVec.add_zero, vm, um]; rfl
  rw [← sm_syn, ← hx, ← hy, hw, sf2RedEff, hv, (addEff u).1, (sf1Eff s).2, hu, (sf1Eff s).1, plus_addC]

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x1e24#64 else 0x1e30#64) (sp : s.getReg .x2 = e.sp)
    (x1 : s.getReg .x1 = 7#64) (x6 : s.getReg .x6 = (rq a).l) (x7 : s.getReg .x7 = 135#64)
    (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 20 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = 0x1e50#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    rw [if_pos h]
    have st1 := sblk 75 3 sg1 rfl (by decide) s pc (by
      simp only [Result.obligs, sg1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
      exact e.slotOk (k := 64) (by decide) (by decide))
    set u := sg1.res.toState s with hu
    have ur : RegsPreserved work s u := resRegs rfl s
    have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
    have st2 := sblk 78 8 sgJoin rfl (by decide) u rfl (by simp [Result.obligs, sgJoin.res, Oblig.all])
    refine ⟨_, 11, 20, le_rfl, le_rfl, st1.trans st2, rfl, ur.trans (resRegs (clob := work) rfl u) (by decide) (by decide),
      fun z => (resMem rfl u z).trans (um z), rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sgJoin.res, hu, sg1.res, RegFile.get, E.eval, BinOp.eval, sp,
      hi, x1, x7, BitVec.reduceToNat, Nat.reduceMod]; rfl
  · rename_i h
    rw [if_neg h]
    have st := sblk 78 8 sgJoin rfl (by decide) s pc (by simp [Result.obligs, sgJoin.res, Oblig.all])
    refine ⟨_, 8, 14, by decide, by decide, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sgJoin.res, RegFile.get, E.eval, BinOp.eval, x1, x6, x7,
      BitVec.reduceToNat, Nat.reduceMod]; rfl

structure Saved (e : Env gd p) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x1df4#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t k c, k ≤ 65 ∧ c ≤ 77 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 63 1 sa1 rfl (by decide) s pc (by simp [Result.obligs, sa1.res, Oblig.all])
  set u1 := sa1.res.toState s with hu1
  have u1p : u1.pc = 0x1e70#64 := by simp only [hu1, Result.toState_pc, sa1.res, E.eval] <;> rfl
  have st2 := addRun u1p
  set u2 := addBlk.res.toState u1 with hu2
  have u2p : u2.pc = 0x1df8#64 := by
    simp only [hu2, hu1, Result.toState_pc, Result.toState_getReg, addBlk.res, sa1.res, E.eval, BinOp.eval,
      RegFile.get] <;> rfl
  have r1 : RegsPreserved work s u1 := resRegs rfl s
  have r2 : RegsPreserved work u1 u2 := resRegs rfl u1
  have m1 : ∀ z, u1.getMem z = s.getMem z := resMem rfl s
  have m2 : ∀ z, u2.getMem z = u1.getMem z := resMem rfl u1
  have sp2 : u2.getReg .x2 = e.sp := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans sp)
  have st3 := sblk 64 5 sa2 rfl (by decide) u2 u2p (by
    simp only [Result.obligs, sa2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp2, and_true]
    exact ⟨e.slotOk (k := 48) (by decide) (by decide), e.slotOk (k := 40) (by decide) (by decide),
      e.slotOk (k := 32) (by decide) (by decide)⟩)
  set u3 := sa2.res.toState u2 with hu3
  have u3p : u3.pc = 0x1e70#64 := by simp only [hu3, Result.toState_pc, sa2.res, E.eval] <;> rfl
  have st4 := addRun u3p
  set u4 := addBlk.res.toState u3 with hu4
  have u4p : u4.pc = 0x1e0c#64 := by
    simp only [hu4, hu3, Result.toState_pc, Result.toState_getReg, addBlk.res, sa2.res, E.eval, BinOp.eval,
      RegFile.get] <;> rfl
  have r3 : RegsPreserved work u2 u3 := resRegs rfl u2
  have r4 : RegsPreserved work u3 u4 := resRegs rfl u3
  have m3 : ∀ z, u3.getMem z = u2.getMem z := resMem rfl u2
  have m4 : ∀ z, u4.getMem z = u3.getMem z := resMem rfl u3
  have sp4 : u4.getReg .x2 = e.sp := (r4 _ (by decide)).trans ((r3 _ (by decide)).trans sp2)
  have mm : ∀ z, u4.getMem z = s.getMem z := fun z => (m4 z).trans ((m3 z).trans ((m2 z).trans (m1 z)))
  have st5 := sblk 69 6 sa3 rfl (by decide) u4 u4p (by
    simp only [Result.obligs, sa3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp4, and_true]
    exact ⟨e.slotOk (k := 24) (by decide) (by decide), e.slotOk (k := 56) (by decide) (by decide)⟩)
  set u := sa3.res.toState u4 with hu
  have r5 : RegsPreserved work u4 u := resRegs rfl u4
  have um5 : ∀ z, u.getMem z = u4.getMem z := resMem rfl u4
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  have ur : RegsPreserved work s u := join (join (join (join r1 r2) r3) r4) r5
  have um : ∀ z, u.getMem z = s.getMem z := fun z => (um5 z).trans (mm z)
  have up : u.pc = if j = 1 then 0x1e24#64 else 0x1e30#64 := by
    simp only [hu, Result.toState_pc, sa3.res, E.eval, BinOp.eval, CmpOp.eval, sp4, mm, mem.lane]
    clear * - hj; revert j; decide
  have u1r : u.getReg .x1 = 7#64 := rfl
  have u6r : u.getReg .x6 = (rq a).l := by
    simp only [hu, Result.toState_getReg, sa3.res, RegFile.get, E.eval, BinOp.eval, sp4, mm, mem.ql]
  have u7r : u.getReg .x7 = 135#64 := rfl
  have ux : abc u = accum a b := by
    have z : (xyz s).h = 0 := by rw [hy]; rfl
    have e2 : ∀ k, u2.getMem (u2.getReg .x2 + k) = s.getMem (e.sp + k) := fun k => by rw [sp2, m2, m1]
    rw [accum, ← hx, ← hy, hu, sa3Eff, hu4, (addEff u3).1, hu3, (sa2Eff u2).1, (sa2Eff u2).2, e2, e2, e2,
      mem.l, mem.m, mem.h, hu2, (addEff u1).1, hu1, (sa1Eff s).1, (sa1Eff s).2,
      plus_addC (plus _ _), plus_addC (abc s), z]
    simp only [add_zero]
  clear_value u u1 u2 u3 u4
  obtain ⟨v, kg, cg, hkg, hcg, st6, vp, vr, vm, vx, vy⟩ := gridRun up ((ur _ (by decide)).trans sp)
    u1r u6r u7r ((um _).trans mem.qm)
  obtain ⟨t, st7, tp, tr, tm, tn⟩ := finalRun vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, _, _, by simp only [sa1.res, sa2.res, sa3.res]; omega, by simp only [sa1.res, sa2.res, sa3.res]; omega, (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).trans st7, ?_,
    join (join ur vr) tr, fun z => (tm z).trans ((vm z).trans (um z)), tn⟩
  rw [tp, vm, um]

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
