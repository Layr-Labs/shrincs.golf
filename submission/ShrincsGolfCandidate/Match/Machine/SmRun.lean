-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify V2): the adds at 0x1f04, 0x1f18, 0x1f7c call the copy at 0x1fb0 (`addRun`); `accumRun` 60/69, `finalRun` 23/26.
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

shrincs_block sr := symRun {} (scut 22 36) 0x1e48#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x1e48#64)
    (h10 : s.getReg .x10 = ptr) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, Steps Survive.verifyImage s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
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

shrincs_block sa1 := symRun {} (scut 69 1) 0x1f04#64 40
shrincs_block sb3 := symRun {} (scut 112 9) 0x1fb0#64 40
shrincs_block sa2 := symRun {} (scut 70 5) 0x1f08#64 40
shrincs_block sa3 := symRun {} (scut 75 3) 0x1f1c#64 40
shrincs_block sg0 := symRun {} (scut 78 10) 0x1f28#64 40
shrincs_block sg1 := symRun {} (scut 88 10) 0x1f50#64 40
shrincs_block sf1 := symRun {} (scut 98 2) 0x1f78#64 40
shrincs_block sf2 := symRun {} (scut 100 12) 0x1f80#64 40

/-- Yukon V2: the shared 192-bit add at 0x1fb0, called with `jal x7`. -/
theorem addRun {s : MachineState} (pc : s.pc = 0x1fb0#64) :
    Steps Survive.verifyImage s 9 9 (sb3.res.toState s) :=
  sblk 112 9 sb3 rfl (by decide) s pc trivial

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x1f78#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, Steps Survive.verifyImage s 23 26 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have s1 := sblk 98 2 sf1 rfl (by decide) s pc trivial
  set u := sf1.res.toState s with hu
  have s2 := addRun (s := u) rfl
  set v := sb3.res.toState u with hv
  have v2 : v.getReg .x2 = e.sp := sp
  have s3 := sblk 100 12 sf2 rfl (by decide) v (by rw [hv, hu]; simp only [Result.toState_pc, sb3.res, E.eval, BinOp.eval, Result.toState_getReg, sf1.res, RegFile.get]; decide) (by
    simp only [Result.obligs, sf2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  refine ⟨_, (s1.trans s2).trans s3, ?_, join (join (resRegs (clob := work) rfl s) (resRegs (clob := work) rfl u))
    (resRegs (clob := work) rfl v), fun z => ((resMem rfl v z).trans (resMem rfl u z)).trans (resMem rfl s z), toNode ?_⟩
  · simp only [Result.toState_pc, sf2.res, E.eval, BinOp.eval, v2, BitVec.add_zero]
    rw [resMem rfl u, resMem rfl s]; rfl
  rw [← sm_syn, ← hx, ← hy]
  simp only [hv, hu, abc, xyz, Result.toState_getReg, sf2.res, sb3.res, sf1.res, RegFile.get, E.eval, BinOp.eval,
    BitVec.reduceToNat, Nat.reduceMod]
  rfl

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x1f50#64 else 0x1f28#64) (sp : s.getReg .x2 = e.sp)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t, Steps Survive.verifyImage s 10 16 t ∧ t.pc = 0x1f78#64 ∧ RegsPreserved work s t ∧
      (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    rw [if_pos h]
    have st := sblk 88 10 sg1 rfl (by decide) s pc (by
      simp only [Result.obligs, sg1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
      exact e.slotOk (k := 64) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg1.res, RegFile.get, E.eval, BinOp.eval, sp, hi]; rfl
  · rename_i h
    rw [if_neg h]
    have st := sblk 78 10 sg0 rfl (by decide) s pc (by
      simp only [Result.obligs, sg0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
      exact e.slotOk (k := 56) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg0.res, RegFile.get, E.eval, BinOp.eval, sp, lo]; rfl

structure Saved (e : Env gd p) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x1f04#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t, Steps Survive.verifyImage s 60 69 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have s1 := sblk 69 1 sa1 rfl (by decide) s pc trivial
  set u1 := sa1.res.toState s with hu1
  have s2 := addRun (s := u1) rfl
  set u2 := sb3.res.toState u1 with hu2
  have x2 : u2.getReg .x2 = e.sp := sp
  have s3 := sblk 70 5 sa2 rfl (by decide) u2 (by rw [hu2, hu1]; simp only [Result.toState_pc, sb3.res, E.eval, BinOp.eval, Result.toState_getReg, sa1.res, RegFile.get]; decide) (by
    simp only [Result.obligs, sa2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2, and_true]
    exact ⟨e.slotOk (k := 48) (by decide) (by decide),
      e.slotOk (k := 40) (by decide) (by decide), e.slotOk (k := 32) (by decide) (by decide)⟩)
  set u3 := sa2.res.toState u2 with hu3
  have s4 := addRun (s := u3) rfl
  set u4 := sb3.res.toState u3 with hu4
  have x4 : u4.getReg .x2 = e.sp := sp
  have s5 := sblk 75 3 sa3 rfl (by decide) u4 (by rw [hu4, hu3]; simp only [Result.toState_pc, sb3.res, E.eval, BinOp.eval, Result.toState_getReg, sa2.res, RegFile.get]; decide) (by
    simp only [Result.obligs, sa3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x4, and_true]
    exact e.slotOk (k := 24) (by decide) (by decide))
  set u := sa3.res.toState u4 with hu
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  have ur : RegsPreserved work s u :=
    join (join (join (join (resRegs (clob := work) rfl s) (resRegs (clob := work) rfl u1))
      (resRegs (clob := work) rfl u2)) (resRegs (clob := work) rfl u3)) (resRegs (clob := work) rfl u4)
  have um : ∀ z, u.getMem z = s.getMem z := fun z =>
    ((((resMem rfl u4 z).trans (resMem rfl u3 z)).trans (resMem rfl u2 z)).trans (resMem rfl u1 z)).trans
      (resMem rfl s z)
  have up : u.pc = if j = 1 then 0x1f50#64 else 0x1f28#64 := by
    simp only [hu, Result.toState_pc, sa3.res, E.eval, BinOp.eval, CmpOp.eval, x4]
    rw [resMem rfl u3, resMem rfl u2, resMem rfl u1, resMem rfl s, mem.lane]
    clear * - hj; revert j; decide
  have ux : abc u = accum a b := by
    have z : (xyz s).h = 0 := by rw [hy]; rfl
    change s.getReg .x15 = 0#64 at z
    rw [accum, ← hx, ← hy]
    simp only [hu, hu4, hu3, hu2, hu1, abc, xyz, Result.toState_getReg, sa3.res, sb3.res, sa2.res, sa1.res,
      RegFile.get, E.eval, BinOp.eval, sp, plus, z, BitVec.add_zero, Result.toState_getMem, memEval, Addr.eval,
      mem.l, mem.m, mem.h]
    rfl
  have st := (((s1.trans s2).trans s3).trans s4).trans s5
  clear_value u u1 u2 u3 u4
  obtain ⟨v, st2, vp, vr, vm, vx, vy⟩ := gridRun up ((ur _ (by decide)).trans sp)
    ((um _).trans mem.ql) ((um _).trans mem.qm)
  obtain ⟨t, st3, tp, tr, tm, tn⟩ := finalRun vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, Steps.of_eq ((st.trans st2).trans st3) rfl rfl, ?_, (ur.trans vr (by decide) (by decide) (c := work)).trans tr (by decide) (by decide),
    fun z => (tm z).trans ((vm z).trans (um z)), tn⟩
  rw [tp, vm, um]

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
