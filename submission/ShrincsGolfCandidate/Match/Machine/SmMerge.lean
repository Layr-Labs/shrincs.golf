import ShrincsGolfCandidate.Match.Machine.SmRed
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel

-- === inlined from SmSyn.lean ===
namespace ShrincsGolfCandidate.S2769.Machine.SM
open RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0
theorem carry_val (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def plus (x y : Trio) : Trio :=
  let c := carry x.l y.l
  ⟨x.l + y.l, x.m + y.m + c, x.h + y.h + carry x.m y.m + carry (x.m + y.m) c⟩

theorem plus_val (x y : Trio) (h : val x + val y < 2^192) :
    val (plus x y) = val x + val y := by
  have h0 := carry_val x.l y.l
  have h1 := carry_val x.m y.m
  have h2 := carry_val (x.m + y.m) (carry x.l y.l)
  have := (x.l + y.l).isLt
  have := (x.m + y.m + carry x.l y.l).isLt
  simp only [val, plus] at h ⊢
  rw [BitVec.toNat_add (x.h + y.h + _), BitVec.toNat_add (x.h + y.h), BitVec.toNat_add x.h]
  omega

def scaled (x k : Word) (s t : Nat) : Trio :=
  let l := x * k
  let h := rv64_mulhu x k
  ⟨l <<< s, l >>> t ||| h <<< s, h >>> t⟩

theorem scaled_val (x k : Word) (s t : Nat) (hs : s + t = 64) :
    val (scaled x k s t) = x.toNat * k.toNat * 2^s := by
  have e : (2:Nat)^64 = 2^s * 2^t := by rw [← pow_add, hs]
  have lt : ((x*k) >>> t).toNat < 2^s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← e]
    exact (x*k).isLt
  simp only [scaled, val]
  rw [cat _ _ _ (by omega) lt, show 64-s=t by omega]
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_mul, rv64_mulhu_toNat]
  generalize x.toNat * k.toNat = p
  have sh : (p % 2^64 * 2^s) % 2^64 = (p % 2^64 % 2^t) * 2^s := by
    conv_lhs => rhs; rw [e, Nat.mul_comm]
    rw [Nat.mul_mod_mul_right]
  rw [sh]
  have d0 := Nat.mod_add_div (p % 2^64) (2^t)
  have d1 := Nat.mod_add_div (p / 2^64) (2^t)
  have d2 := Nat.mod_add_div p (2^64)
  rw [show (2:Nat)^128 = 2^64*2^64 by rfl]
  have e128 : (2:Nat)^64 * 2^64 = 2^64 * (2^s * 2^t) := congrArg (2^64 * ·) e
  calc
    _ = (p % 2^64 % 2^t + 2^t * (p % 2^64 / 2^t) + 2^64 * (p / 2^64 % 2^t + 2^t * (p / 2^64 / 2^t))) * 2^s := by
      rw [e128, show 2^64 * (p % 2^64 / 2^t + p / 2^64 % 2^t * 2^s) = 2^s * 2^t * (p % 2^64 / 2^t) + 2^64 * (p / 2^64 % 2^t * 2^s) by rw [← e, Nat.mul_add]]
      ring
    _ = _ := by rw [d0, d1, d2]

def offset (j : Nat) (q : Trio) :=
  if j = 1 then scaled q.m 18225 50 14 else scaled q.l 135 57 7

theorem offset_val (j : Nat) (q : Trio) (hq : val q < 2^128) :
    val (offset j q) = smA j (val q) ∧ val (offset j q) < 2^130 := by
  have hl := q.l.isLt
  have hm := q.m.isLt
  unfold val at hq
  unfold offset
  split
  · subst j
    rw [scaled_val _ _ _ _ (by decide)]
    change q.m.toNat * 18225 * 2^50 = smA1 (val q) ∧ q.m.toNat * 18225 * 2^50 < 2^130
    unfold smA1 SM_S1 SM_B val
    omega
  · rename_i h
    rw [scaled_val _ _ _ _ (by decide), show smA j = smA0 by unfold smA; split <;> first | contradiction | rfl]
    simp only [smA0, SM_S0, SM_B, val, BitVec.reduceToNat]
    omega

def reduce (x : Trio) := finish x.l x.m (rem (x.h <<< 7 ||| x.m >>> 57))

theorem reduce_val (x : Trio) (h : val x < 2^185) :
    val (reduce x) = val x % CHAIN_RADIX := by
  have := x.l.isLt
  have := x.m.isLt
  have hm : (x.m >>> 57).toNat < 2^7 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [reduce, finish_val, remN, BitVec.or_comm, cat _ _ _ (by decide) hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [val, CHAIN_RADIX, HI_A] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega : x.h.toNat < 2^(64-7))]
  omega

def accum (a b : BitVec 256) := plus (plus (rx b) (rq b)) (rx a)

theorem sm_syn (a b : BitVec 256) (j : Nat) :
    reduce (plus (accum a b) (offset j (rq a))) = limbs (smSyn (smA j) a b) := by
  obtain ⟨ha, qa, la⟩ := sm_red a
  obtain ⟨hb, qb, lb⟩ := sm_red b
  obtain ⟨hg, lg⟩ := offset_val j (rq a) (qa.symm ▸ la)
  have va : val (rx a) = a.toNat % CHAIN_RADIX := by rw [ha, val_limbs, mergeNodeOf_toNat]
  have vb : val (rx b) = b.toNat % CHAIN_RADIX := by rw [hb, val_limbs, mergeNodeOf_toNat]
  have ma : val (rx a) < 2^129 := by rw [ha, val_limbs]; exact (mergeNodeOf a).isLt
  have mb : val (rx b) < 2^129 := by rw [hb, val_limbs]; exact (mergeNodeOf b).isLt
  have e1 := plus_val (rx b) (rq b) (by omega)
  have e2 : val (accum a b) = val (plus (rx b) (rq b)) + val (rx a) := plus_val _ _ (by omega)
  have e3 := plus_val (accum a b) (offset j (rq a)) (by omega)
  apply val_inj
  rw [reduce_val _ (by omega), e3, e2, e1, hg, qa, qb, va, vb, val_limbs, smSyn_toNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.SM

-- === inlined from SmRun.lean ===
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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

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

shrincs_block sr := symRun {} (scut 16 36) 0x1c80#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x1c80#64)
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

/-! Yukon #8 + P3v: the three 192-bit adds call `addBlk` at 0x1de8, the two grid multiply-shift
branches share `sgJoin` at 0x1da8, and the final reduction tail jumps to `redTail` at 0x1d24. -/
shrincs_block redTail := symRun {} (scut 45 7) 0x1cf4#64 40
shrincs_block addBlk := symRun {} (scut 94 9) 0x1db8#64 40
shrincs_block sa1 := symRun {} (scut 63 1) 0x1d3c#64 40
shrincs_block sa2 := symRun {} (scut 64 5) 0x1d40#64 40
shrincs_block sa3 := symRun {} (scut 69 6) 0x1d54#64 40
shrincs_block sg1 := symRun {} (scut 75 3) 0x1d6c#64 40
shrincs_block sgJoin := symRun {} (scut 78 8) 0x1d78#64 40
shrincs_block sf1 := symRun {} (scut 86 2) 0x1d98#64 40
shrincs_block sf2 := symRun {} (scut 88 6) 0x1da0#64 40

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

theorem addRun {s : MachineState} (pc : s.pc = 0x1db8#64) :
    Steps Survive.verifyImage s 9 9 (addBlk.res.toState s) :=
  sblk 94 9 addBlk rfl (by decide) s pc (by simp [Result.obligs, addBlk.res, Oblig.all])

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x1d98#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, Steps Survive.verifyImage s 24 27 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 86 2 sf1 rfl (by decide) s pc (by simp [Result.obligs, sf1.res, Oblig.all])
  set u := sf1.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have up : u.pc = 0x1db8#64 := by simp only [hu, Result.toState_pc, sf1.res, E.eval] <;> rfl
  have st2 := addRun up
  set v := addBlk.res.toState u with hv
  have vr : RegsPreserved work u v := resRegs rfl u
  have vm : ∀ z, v.getMem z = u.getMem z := resMem rfl u
  have vp : v.pc = 0x1da0#64 := by
    simp only [hv, hu, Result.toState_pc, Result.toState_getReg, addBlk.res, sf1.res, E.eval, BinOp.eval,
      RegFile.get] <;> rfl
  have v2 : v.getReg .x2 = e.sp := (vr _ (by decide)).trans ((ur _ (by decide)).trans sp)
  have st3 := sblk 88 6 sf2 rfl (by decide) v vp (by
    simp only [Result.obligs, sf2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  set w := sf2.res.toState v with hw
  have wr : RegsPreserved work v w := resRegs rfl v
  have wm : ∀ z, w.getMem z = v.getMem z := resMem rfl v
  have wp : w.pc = 0x1cf4#64 := rfl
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
    (pc : s.pc = if j = 1 then 0x1d6c#64 else 0x1d78#64) (sp : s.getReg .x2 = e.sp)
    (x1 : s.getReg .x1 = 7#64) (x6 : s.getReg .x6 = (rq a).l) (x7 : s.getReg .x7 = 135#64)
    (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 20 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = 0x1d98#64 ∧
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
    (pc : s.pc = 0x1d3c#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t k c, k ≤ 65 ∧ c ≤ 77 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st1 := sblk 63 1 sa1 rfl (by decide) s pc (by simp [Result.obligs, sa1.res, Oblig.all])
  set u1 := sa1.res.toState s with hu1
  have u1p : u1.pc = 0x1db8#64 := by simp only [hu1, Result.toState_pc, sa1.res, E.eval] <;> rfl
  have st2 := addRun u1p
  set u2 := addBlk.res.toState u1 with hu2
  have u2p : u2.pc = 0x1d40#64 := by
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
  have u3p : u3.pc = 0x1db8#64 := by simp only [hu3, Result.toState_pc, sa2.res, E.eval] <;> rfl
  have st4 := addRun u3p
  set u4 := addBlk.res.toState u3 with hu4
  have u4p : u4.pc = 0x1d54#64 := by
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
  have up : u.pc = if j = 1 then 0x1d6c#64 else 0x1d78#64 := by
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

-- === inlined from SmMask.lean ===
namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

def maskRegs : List Reg := [.x5,.x6,.x7,.x28,.x29]

shrincs_block ma0 := symRun {} (scut 0 3) 0x1c40#64 40
shrincs_block ma1 := symRun {} (scut 3 3) 0x1c4c#64 40
shrincs_block ma2 := Survive.follow {} 0x1c58#64 (scut 6 1) SymState.init [(Survive.predPC,Survive.predBody),(0x1c5c#64,scut 7 2)]
shrincs_block ma3 := symRun {} (scut 9 5) 0x1c64#64 40
shrincs_block ma4 := symRun {} (scut 12 2) 0x1c70#64 40
shrincs_block ma5 := symRun {} (scut 14 2) 0x1c78#64 40
shrincs_block ma7 := symRun {} (scut 15 1) 0x1c7c#64 40

theorem nonce_link : CodeAt Survive.verifyImage Survive.VF_PC_nonce_merge Survive.CODE_nonce_merge := by
  have h := CodeAt.sub Survive.codeAt_routines 717 34 (by rw [Survive.routineWords_length]; decide)
  rw [show (Survive.routineWords.drop 717).take 34 = Survive.CODE_nonce_merge by decide +kernel] at h
  exact h

abbrev qcut (off n : Nat) := (Survive.CODE_nonce_merge.drop off).take n

theorem qblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (qcut off n) pc fuel = some r) (hp : pc = Survive.VF_PC_nonce_merge + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ Survive.CODE_nonce_merge.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub nonce_link off n hl) s hpc ho

shrincs_block special := symRun {} (qcut 8 2) 0x1c00#64 40

def testW (x y : Word) : Word := if x.ult y then 1#64 else 0#64
def countW (x : Word) := testW (x >>> 6) 3#64 + testW ((x >>> 3) &&& 7#64) 3#64
def flag (b : Bool) : Word := if b then 1#64 else 0#64

theorem maskDigits : ∀ t < 512,
    let x := BitVec.ofNat 64 t
    testW (countW x) 2#64 = flag (decide (smAhead t 2 < 2)) ∧
    testW (countW x + testW (x &&& 7#64) 3#64) 2#64 = flag (decide (smAhead t 3 < 2)) := by decide +kernel

theorem maskFew (t k : Nat) (hk : k < 2) : smAhead t k < 2 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp [smAhead]
  · simp only [smAhead]; split <;> decide

theorem maskJoin {i k l : MachineState} (a : RegsPreserved maskRegs i k) (b : RegsPreserved maskRegs k l) :
    RegsPreserved maskRegs i l := a.trans b (by decide) (by decide)

theorem maskTail {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x1c58#64) (v1 : v.getReg .x1 = 0x1e20#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 14 ∧ Steps Survive.verifyImage v n n z ∧ z.pc = 0x1e20#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := Survive.follow_run ma2 (CodeAt.sub Survive.codeAt_VF_sm 6 1 (by decide)) ⟨Survive.predAt,CodeAt.sub Survive.codeAt_VF_sm 7 2 (by decide),trivial⟩ v vp (by simp [Result.obligs, ma2.res, Oblig.all])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved maskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x1c64#64 else 0x1c70#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w1 := (wr .x1 (by decide)).trans v1
  have w5 : w.getReg .x5 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]; rfl
  clear_value w
  split at wp
  · rename_i h
    have sl := sblk 9 5 ma3 rfl (by decide) w wp (by simp [Result.obligs, ma3.res, Oblig.all])
    refine ⟨_, 14, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma3.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma3.res, E.eval, BinOp.eval, w1]; rfl
    · simp only [Result.toState_getReg, ma3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := sblk 12 2 ma4 rfl (by decide) w wp (by simp [Result.obligs, ma4.res, Oblig.all])
    refine ⟨_, 11, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w1]; rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x1c4c#64) (u1 : u.getReg .x1 = 0x1e20#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 17 ∧ Steps Survive.verifyImage u n n z ∧ z.pc = 0x1e20#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblk 3 3 ma1 rfl (by decide) u up (by simp [Result.obligs, ma1.res, Oblig.all])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x1c78#64 else 0x1c58#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v1 := (vr .x1 (by decide)).trans u1
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have sy := sblk 14 2 ma5 rfl (by decide) v vp (by simp [Result.obligs, ma5.res, Oblig.all])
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

theorem maskEdge {u : MachineState} {r : Nat} (t : Nat) (hr : r < 15) (mid : ¬ (2 ≤ r ∧ r < 14))
    (up : u.pc = 0x1c00#64) (ra : u.getReg .x1 = 0x1e20#64)
    (x6 : u.getReg .x6 = BitVec.ofNat 64 r + 18446744073709551614#64) :
    ∃ z n, n ≤ 4 ∧ Steps Survive.verifyImage u n n z ∧ z.pc = (if r = 1 then 0x1c08#64 else 0x1e20#64) ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
    have sq := qblk 8 2 special rfl (by decide) u up (by simp [Result.obligs, special.res, Oblig.all])
    let v := special.res.toState u
    have vr : RegsPreserved maskRegs u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1e20#64 := (vr _ (by decide)).trans ra
    have vp : v.pc = if r = 1 then 0x1c08#64 else 0x1c7c#64 := by
      simp only [v, Result.toState_pc, special.res, E.eval, BinOp.eval, CmpOp.eval, Result.toState_getReg, RegFile.get, x6]
      clear * - hr mid; revert r; decide +kernel
    have v5 : v.getReg .x5 = flag (smMasked r t) := by
      rw [show smMasked r t = decide (r = 1) by simp [smMasked]; omega]
      simp only [v, Result.toState_getReg, special.res, RegFile.get, E.eval, BinOp.eval, x6]
      clear * - hr mid; revert r; decide +kernel
    have sv : Steps Survive.verifyImage u 2 2 v := sq
    clear_value v
    split at vp
    · rename_i h
      exact ⟨v,2,by decide,sv,by rw [if_pos h, vp],vr,vm,v5⟩
    · rename_i h
      have ret := sblk 15 1 ma7 rfl (by decide) v vp (by simp [Result.obligs, ma7.res, Oblig.all])
      refine ⟨_,3,by decide,sv.trans ret,?_,maskJoin vr (resRegs rfl v),
        fun z => (resMem (r := ma7.res) rfl v z).trans (vm z),v5⟩
      simp only [Result.toState_pc, ma7.res, E.eval, BinOp.eval, v1, if_neg h]; rfl

theorem maskRun {s : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (pc : s.pc = 0x1c40#64) (ra : s.getReg .x1 = 0x1e20#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 20 ∧ Steps Survive.verifyImage s n n z ∧ z.pc = (if r = 1 then 0x1c08#64 else 0x1e20#64) ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblk 0 3 ma0 rfl (by decide) s pc (by simp [Result.obligs, ma0.res, Oblig.all])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x1c4c#64 else 0x1c00#64 := by
    simp only [hu, Result.toState_pc, ma0.res, E.eval, BinOp.eval, CmpOp.eval, x6]
    clear * - hr; revert r; decide +kernel
  have u1 := (ur .x1 (by decide)).trans ra
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    rw [if_neg mid] at up
    have u6 : u.getReg .x6 = BitVec.ofNat 64 r + 18446744073709551614#64 := by
      simp only [hu, Result.toState_getReg, ma0.res, RegFile.get, E.eval, BinOp.eval, x6]
    clear_value u
    obtain ⟨z,n,hn,st1,zp,zr,zm,z5⟩ := maskEdge t hr mid up u1 u6
    exact ⟨z,3+n,by omega,st.trans st1,zp,maskJoin ur zr,fun a => (zm a).trans (um a),z5⟩
  have nr : r ≠ 1 := by omega
  rw [if_neg nr]
  rw [if_pos mid] at up
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2) := by
    simp only [hu, Result.toState_getReg, ma0.res, RegFile.get, E.eval, BinOp.eval, x6]
    rw [show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2^64-2) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have u5 : u.getReg .x5 = BitVec.ofNat 64 t := x5 mid.1 mid.2
  clear_value u
  obtain ⟨z,n,hn,st1,zp,zr,zm,z5⟩ := maskMid hr ht up u1 u5 u6
  refine ⟨z,3+n,by omega,st.trans st1,zp,maskJoin ur zr,fun a => (zm a).trans (um a),?_⟩
  rw [show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, nr, mid.1, mid.2]]; exact z5


def wideBytes : List Byte := [0,127,215,63,255,255,23,63,255,255,23,63,255,255,0,0]

theorem wideTable {s : MachineState} (fr : Fr e s) (r : Nat) (hr : r < 14) :
    (s.getByte (BitVec.ofNat 64 (Survive.RO_F_MASKS_WIDE+r))).zeroExtend 64 =
      BitVec.ofNat 64 ((smMasks 32).getD r 0) := by
  have data := e.ro.section (addr := Survive.RO_F_MASKS_WIDE) (bs := wideBytes) (by
    have h6 : 6 < Survive.dataSections.length := by decide
    exact List.mem_of_getElem (show Survive.dataSections[6] = (Survive.RO_F_MASKS_WIDE,wideBytes) by rfl))
  have a := (fr.get 0xffcf70 (by right; right; decide)).trans (data 0 (by decide))
  have b := (fr.get 0xffcf78 (by right; right; decide)).trans (data 1 (by decide))
  by_cases lt : r < 8
  · rw [byteAt s _ r (by decide) lt (by decide),a]
    clear * - lt
    revert r; decide +kernel
  · rw [show Survive.RO_F_MASKS_WIDE+r = 0xffcf78+(r-8) by unfold Survive.RO_F_MASKS_WIDE; omega,
      byteAt s _ _ (by decide) (by omega) (by decide),b]
    clear * - hr lt
    revert r; decide +kernel

theorem maskSmall (r t : Nat) (hr : r < 14) (ht : t < 512) :
    smMaskedAt 16 r t = smMasked r t := by
  have a : t/64%8 = t/64 := by omega
  have eq : ∀ n < 4, smAhead t n =
      (if 0 < n ∧ t/64 < 3 then 1 else 0) + (if 1 < n ∧ t/8%8 < 3 then 1 else 0) +
      (if 2 < n ∧ t%8 < 3 then 1 else 0) := by
    intro n hn
    interval_cases n <;> simp [smAhead,a]
  unfold smMaskedAt smMasked smClass
  rw [eq _ (by unfold smRest; omega)]
  simp only [ite_and]
  by_cases hx : t/64 < 3 <;> by_cases hy : t/8%8 < 3 <;> by_cases hz : t%8 < 3 <;>
    simp only [hx,hy,hz,ite_true,ite_false] <;> clear * - hr <;> revert r <;> decide +kernel

def routeCode := (Survive.helperWords.drop 116).take 27
theorem route_link : CodeAt Survive.verifyImage Survive.VF_PC_mask routeCode :=
  CodeAt.sub Survive.codeAt_helpers 116 27 (by rw [Survive.helperWords_length])
abbrev route (off n : Nat) := (routeCode.drop off).take n

theorem route_block (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (route off n) pc fuel = some r)
    (hp : pc = Survive.VF_PC_mask + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ 27)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub route_link off n (by
    simp only [routeCode,List.length_take,List.length_drop,Survive.helperWords_length]; omega)) s hpc ho

shrincs_block mz := symRun {} (route 0 1) 0x2670#64 40
shrincs_block mu := symRun {} (route 1 4) 0x2674#64 40
shrincs_block mr := symRun {} (route 5 2) 0x2684#64 40
shrincs_block mr1 := symRun {} (route 7 3) 0x268c#64 40
shrincs_block mclass := Survive.follow {} 0x26a8#64 (route 14 1) SymState.init [(Survive.predPC,Survive.predBody),(0x26ac#64,route 15 6)]
shrincs_block mtest := symRun {} (route 21 3) 0x26c4#64 40
shrincs_block mok := symRun {} (route 24 2) 0x26d0#64 40
shrincs_block mret := symRun {} (route 26 1) 0x26d8#64 40
shrincs_block maddr := symRun {} (route 10 3) 0x2698#64 40

theorem routeLoad {s : MachineState} {r : Nat} (hr : r < 14) (pc : s.pc = 0x2698)
    (x9 : s.getReg .x9 = BitVec.ofNat 64 r) (fr : Fr e s) :
    ∃ t, Steps Survive.verifyImage s 4 4 t ∧ t.pc = 0x26a8 ∧
      RegsPreserved [.x6] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = BitVec.ofNat 64 ((smMasks 32).getD r 0) := by
  have st := route_block 10 3 maddr rfl (by decide) s pc trivial
  let u := maddr.res.toState s
  have ur : RegsPreserved [.x6] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have addr : u.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (Survive.RO_F_MASKS_WIDE+r) := by
    simp only [u,Result.toState_getReg,maddr.res,RegFile.get,E.eval,BinOp.eval,x9]
    rw [show signExtend12 0#12 = 0#64 from rfl,BitVec.add_zero,BitVec.ofNat_add]
    exact BitVec.add_comm _ _
  have hf : fetch Survive.verifyImage u = some (.base (.LBU .x6 .x6 0#12)) := by
    rw [CodeAt.fetch_at route_link 13 0x00034303#32 rfl u rfl]; rfl
  have st' := Steps.of_lbu hf (by
    rw [addr]; exact accessValid_of_nat _ 1 (by unfold Survive.RO_F_MASKS_WIDE MEMORY_BYTES
                                                rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Nat.mod_one _))
  let v := (u.setReg .x6 ((u.getByte (u.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc+4)
  have vr : RegsPreserved [.x6] u v := fun r hr => by
    unfold v; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  refine ⟨v,st.trans st',rfl,ur.trans vr (by decide) (by decide),fun a => ?_,?_⟩
  · unfold v; rw [MachineState.getMem_setPC,MachineState.getMem_setReg,um]
  · unfold v; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),addr]
    have same : ∀ a, u.getByte a = s.getByte a := by intro a; unfold MachineState.getByte; rw [um]
    rw [same,wideTable fr r hr]

theorem routeClass {s : MachineState} {j : Nat} (hj : j < 512) (pc : s.pc = 0x26a8)
    (x5 : s.getReg .x5 = BitVec.ofNat 64 j) :
    ∃ t, Steps Survive.verifyImage s 13 13 t ∧ t.pc = 0x26c4 ∧
      RegsPreserved [.x7,.x28,.x29] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (smClass j) := by
  have st := Survive.follow_run mclass (CodeAt.sub route_link 14 1 (by decide)) ⟨Survive.predAt,CodeAt.sub route_link 15 6 (by decide),trivial⟩ s pc trivial
  refine ⟨_,st,rfl,resRegs rfl s,resMem rfl s,?_⟩
  simp only [Result.toState_getReg,mclass.res,RegFile.get,E.eval,BinOp.eval,x5]
  clear * - hj
  revert j
  decide +kernel

theorem routeTest {s : MachineState} {j r : Nat} (hr : r < 14) (pc : s.pc = 0x26c4)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 ((smMasks 32).getD r 0))
    (x7 : s.getReg .x7 = BitVec.ofNat 64 (smClass j)) :
    ∃ t, Steps Survive.verifyImage s 3 3 t ∧
      t.pc = (if smMaskedAt 32 r j then 0x26d0 else 0x26d8) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = flag (smMaskedAt 32 r j) := by
  have st := route_block 21 3 mtest rfl (by decide) s pc trivial
  have get : (mtest.res.toState s).getReg .x5 = flag (smMaskedAt 32 r j) := by
    simp only [Result.toState_getReg,mtest.res,RegFile.get,E.eval,BinOp.eval,x6,x7,smMaskedAt]
    have hj : smClass j < 8 := by unfold smClass; split_ifs <;> decide
    generalize smClass j = a at hj ⊢
    clear * - hr hj
    revert r a
    decide +kernel
  refine ⟨_,st,?_,resRegs rfl s,resMem rfl s,get⟩
  simp only [Result.toState_pc,mtest.res,E.eval,CmpOp.eval,BinOp.eval]
  simp only [Result.toState_getReg,mtest.res,RegFile.get,E.eval,BinOp.eval] at get
  simp only [get]
  cases smMaskedAt 32 r j <;> rfl

structure RouteStep (s t : MachineState) (n : Nat) : Prop where
  run : Steps Survive.verifyImage s n n t
  regs : RegsPreserved maskRegs s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem RouteStep.trans {s t u : MachineState} {n m : Nat}
    (a : RouteStep s t n) (b : RouteStep t u m) : RouteStep s u (n+m) :=
  ⟨a.run.trans b.run,maskJoin a.regs b.regs,fun p => (b.mem p).trans (a.mem p)⟩

theorem RouteStep.keep {s t : MachineState} {n : Nat} {r : Nat} (a : RouteStep s t n)
    (lv : Lv e r s) : Lv e r t := lv.step a.regs (memAll a.mem) (by decide)

def maskPC (r : Nat) (b : Bool) : Word :=
  if b && decide (r = 1) then 0x1c08 else 0x1e20

theorem wideEnd {s : MachineState} {r : Nat} {b : Bool} (hr : r < 14)
    (pc : s.pc = if b then 0x26d0 else 0x26d8) (ra : s.getReg .x1 = 0x1e20#64)
    (x9 : s.getReg .x9 = BitVec.ofNat 64 r) (x5 : s.getReg .x5 = flag b) :
    ∃ t n, n ≤ 3 ∧ RouteStep s t n ∧ t.pc = maskPC r b ∧ t.getReg .x5 = flag b := by
  have ret (u : MachineState) (up : u.pc = 0x26d8#64) (ur : u.getReg .x1 = 0x1e20#64) :
      ∃ t, RouteStep u t 1 ∧ t.pc = 0x1e20#64 ∧ t.getReg .x5 = u.getReg .x5 := by
    have st := route_block 26 1 mret rfl (by decide) u up trivial
    refine ⟨_,⟨st,resRegs rfl u,resMem rfl u⟩,?_,rfl⟩
    simp only [Result.toState_pc,mret.res,E.eval,BinOp.eval,ur]; rfl
  cases b with
  | false =>
    obtain ⟨t,a,p,g⟩ := ret s pc ra
    exact ⟨t,1,by decide,a,p,g.trans x5⟩
  | true =>
    have st := route_block 24 2 mok rfl (by decide) s pc trivial
    let u := mok.res.toState s
    have a : RouteStep s u 2 := ⟨st,resRegs rfl s,resMem rfl s⟩
    have up : u.pc = if r = 1 then 0x1c08#64 else 0x26d8#64 := by
      simp only [u,Result.toState_pc,mok.res,E.eval,BinOp.eval,CmpOp.eval,x9]
      clear * - hr; revert r; decide +kernel
    have u5 : u.getReg .x5 = flag true := x5
    clear_value u
    split at up
    · rename_i eq
      exact ⟨u,2,by decide,a,by subst r; exact up,u5⟩
    · rename_i ne
      obtain ⟨t,o,p,g⟩ := ret u up ((a.regs _ (by decide)).trans ra)
      exact ⟨t,3,le_rfl,a.trans o,by simpa [maskPC,ne] using p,g.trans u5⟩

theorem wideRead {s : MachineState} {r j : Nat} (hr : r < 14) (hj : j < 512)
    (pc : s.pc = 0x2698) (ra : s.getReg .x1 = 0x1e20#64)
    (lv : Lv e r s) (x5 : s.getReg .x5 = BitVec.ofNat 64 j) :
    ∃ t n, n ≤ 23 ∧ RouteStep s t n ∧ t.pc = maskPC r (smMaskedAt 32 r j) ∧
      t.getReg .x5 = flag (smMaskedAt 32 r j) := by
  obtain ⟨u,st,up,ug,um,v⟩ := routeLoad hr pc lv.x9 lv.toFr
  obtain ⟨w,sw,wp,wg,wm,c⟩ := routeClass hj up ((ug _ (by decide)).trans x5)
  obtain ⟨y,sy,yp,yg,ym,b⟩ := routeTest hr wp ((wg _ (by decide)).trans v) c
  have a : RouteStep s u 4 := ⟨st,ug.mono (by decide),um⟩
  have d : RouteStep u w 13 := ⟨sw,wg.mono (by decide),wm⟩
  have f : RouteStep w y 3 := ⟨sy,yg.mono (by decide),ym⟩
  have z := (a.trans d).trans f
  obtain ⟨t,n,hn,o,pt,g⟩ := wideEnd hr yp ((z.regs _ (by decide)).trans ra) (z.keep lv).x9 b
  exact ⟨t,20+n,by omega,z.trans o,pt,g⟩

theorem routeStart {s : MachineState} {r : Nat} (hr : r < 14) (pc : s.pc = 0x2670)
    (lv : Lv e r s) :
    ∃ t n, n ≤ 1 ∧ RouteStep s t n ∧ (∀ j, t.getReg j = s.getReg j) ∧
      t.pc = (if r = 0 then 0x1e40 else 0x2674) := by
  have st := route_block 0 1 mz rfl (by decide) s pc trivial
  let u := mz.res.toState s
  have z : RouteStep s u 1 := ⟨st,resRegs rfl s,resMem rfl s⟩
  have p : u.pc = if r = 0 then 0x1e40#64 else 0x2674#64 := by
    simp only [u,Result.toState_pc,mz.res,E.eval,CmpOp.eval,lv.x9]
    clear * - hr; revert r; decide +kernel
  have same : ∀ j, u.getReg j = s.getReg j := fun j => (resRegs (clob := []) (r := mz.res) rfl s) j (by simp)
  exact ⟨u,1,le_rfl,z,same,p⟩

theorem wideEnter {s : MachineState} {r j : Nat} (hr : r < 14) (lo : 0 < r)
    (pc : s.pc = 0x2684) (lv : Lv e r s)
    (x5 : 2 ≤ r → s.getReg .x5 = BitVec.ofNat 64 j)
    (bits : r = 1 → ((s.getReg .x22 <<< 4 ||| s.getReg .x23) &&& 511#64) = BitVec.ofNat 64 j) :
    ∃ t n, n ≤ 5 ∧ RouteStep s t n ∧ t.pc = 0x2698 ∧ t.getReg .x5 = BitVec.ofNat 64 j := by
  have st := route_block 5 2 mr rfl (by decide) s pc trivial
  let u := mr.res.toState s
  have a : RouteStep s u 2 := ⟨st,resRegs rfl s,resMem rfl s⟩
  have up : u.pc = if r = 1 then 0x268c#64 else 0x2698#64 := by
    simp only [u,Result.toState_pc,mr.res,E.eval,CmpOp.eval,lv.x9]
    clear * - hr; revert r; decide +kernel
  split at up
  · rename_i eq
    have w := route_block 7 3 mr1 rfl (by decide) u up trivial
    refine ⟨_,5,le_rfl,a.trans (m := 3) ⟨w,resRegs rfl u,resMem rfl u⟩,rfl,?_⟩
    simp only [Result.toState_getReg,mr1.res,RegFile.get,E.eval,BinOp.eval,
      a.regs .x22 (by decide),a.regs .x23 (by decide)]
    exact bits eq
  · exact ⟨u,2,by decide,a,up,x5 (by omega)⟩

theorem routeRun {s : MachineState} {r j : Nat} (hr : r < 14) (lo : 0 < r) (hj : j < 512)
    (pc : s.pc = 0x2674) (ra : s.getReg .x1 = 0x1e20#64)
    (lv : Lv e r s) (x6 : s.getReg .x6 = BitVec.ofNat 64 r)
    (x5 : 2 ≤ r → s.getReg .x5 = BitVec.ofNat 64 j)
    (bits : r = 1 → ((s.getReg .x22 <<< 4 ||| s.getReg .x23) &&& 511#64) = BitVec.ofNat 64 j) :
    ∃ t n, n ≤ 32 ∧ RouteStep s t n ∧ t.pc = maskPC r (smMaskedAt gd.pos.U r j) ∧
      t.getReg .x5 = flag (smMaskedAt gd.pos.U r j) := by
  have st := route_block 1 4 mu rfl (by decide) s pc (by
    simp [Result.obligs,mu.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval])
  let u := mu.res.toState s
  have a : RouteStep s u 4 := ⟨st,resRegs rfl s,resMem rfl s⟩
  have log : s.getMem 0x1118 = BitVec.ofNat 64 gd.pos.uLog :=
    (lv.toFr.get 0x1118 (by omega)).trans e.dg.uLog
  have up : u.pc = if gd.pos.U = 16 then 0x1c40#64 else 0x2684#64 := by
    simp only [u,Result.toState_pc,mu.res,E.eval,CmpOp.eval,BinOp.eval]
    have range : gd.pos.uLog = 4 ∨ gd.pos.uLog = 5 ∨ gd.pos.uLog = 6 := by
      unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
    unfold HTPos.U
    change s.getMem 4376#64 = _ at log
    simp only [log]
    rcases range with h|h|h <;> simp only [h] <;> rfl
  have u5 : 2 ≤ r → u.getReg .x5 = BitVec.ofNat 64 j := x5
  have u6 : u.getReg .x6 = BitVec.ofNat 64 r := x6
  have u1 : u.getReg .x1 = 0x1e20#64 := ra
  clear_value u
  split at up
  · rename_i narrow
    obtain ⟨t,n,hn,z,pt,reg,mem,g⟩ := maskRun (s := u) (r := r) (by omega) hj up u1
      (fun h _ => u5 h) u6
    rw [narrow,maskSmall r j hr hj]
    refine ⟨t,4+n,by omega,a.trans ⟨z,reg,mem⟩,?_,g⟩
    by_cases h : r = 1
    · simp [maskPC,h,smMasked] at pt ⊢; exact pt
    · simpa [maskPC,h] using pt
  · rename_i wide
    obtain ⟨v,n,hn,b,pv,g⟩ := wideEnter hr lo up (a.keep lv) u5 (by
      simp only [a.regs .x22 (by decide),a.regs .x23 (by decide)]; exact bits)
    obtain ⟨t,m,hm,z,pt,bits'⟩ := wideRead hr hj pv ((b.regs _ (by decide)).trans u1) (b.keep (a.keep lv)) g
    have pick : smMasks gd.pos.U = smMasks 32 := by simp [smMasks,wide]
    simp only [smMaskedAt,pick] at pt bits' ⊢
    exact ⟨t,4+n+m,by omega,(a.trans b).trans z,pt,bits'⟩
end ShrincsGolfCandidate.S2769.Machine.FtsVerP

-- === inlined from SmMerge.lean ===
section E1SmStack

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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

def scratch (e : Env gd p) : List (Nat × Nat) := [(e.sp.toNat + 8, e.sp.toNat + 72)]
def mergeRg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (e.sp.toNat + 8, e.sp.toNat + 104)]

theorem stackNe {b : Word} (h : ∀ r ∈ scratch e, b.toNat < r.1 ∨ r.2 ≤ b.toNat)
    (k : Nat) (hl : 8 ≤ k) (hh : k < 72) : b ≠ e.sp + BitVec.ofNat 64 k := by
  intro eq
  have hb := h _ (List.mem_singleton_self _)
  rw [eq, e.slot (by omega)] at hb
  simp only at hb
  omega

theorem keepOut {s t : MachineState} {b : BitVec 256} (hm : MemEqOutside (scratch e) s t)
    (h : Raw s ADDR_HOUT b) : Raw t ADDR_HOUT b := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [scratch, List.mem_singleton] at hr; subst hr
      left; simp [ADDR_HOUT]; omega)]
  exact h.w0
  exact h.w1
  exact h.w2
  exact h.w3

theorem savedRead (e : Env gd p) : Readable (e.sp + 72#64) := by
  unfold Readable
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨e.slotOk (k := 72) (by decide) (by decide), e.slotOk (k := 80) (by decide) (by decide),
    e.slotOk (k := 88) (by decide) (by decide), e.slotOk (k := 96) (by decide) (by decide)⟩

shrincs_block save1 := symRun {} (scut 52 4) 0x1d10#64 40
shrincs_block save2 := symRun {} (scut 56 7) 0x1d20#64 40

theorem synRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x1d10#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = e.sp + 72#64) (h11 : s.getReg .x11 = ADDR_HOUT)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s (e.sp + 72#64) a) (mb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 148 ∧ c ≤ 196 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblk 52 4 save1 rfl (by decide) s pc (by
    simp only [Result.obligs, save1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    exact ⟨e.slotOk (k := 24) (by decide) (by decide), e.slotOk (k := 16) (by decide) (by decide),
      e.slotOk (k := 8) (by decide) (by decide)⟩)
  set u := save1.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : MemEqOutside (scratch e) s u := by
    intro z hz
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [save1.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, sp]
    exact stackNe hz 24 (by decide) (by decide)
    exact stackNe hz 16 (by decide) (by decide)
    exact stackNe hz 8 (by decide) (by decide)
  have ua : Raw u (e.sp + 72#64) a := by
    constructor
    all_goals
      rw [um _ (by
        intro r hr
        simp only [scratch, List.mem_singleton] at hr; subst hr
        right
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        first
        | exact le_of_eq (e.slot (k := 72) (by decide)).symm
        | rw [e.slot (k := 80) (by decide)]; omega
        | rw [e.slot (k := 88) (by decide)]; omega
        | rw [e.slot (k := 96) (by decide)]; omega)]
    exact ma.w0
    exact ma.w1
    exact ma.w2
    exact ma.w3
  have us : u.getMem (e.sp + 8#64) = s.getReg .x1 ∧ u.getMem (e.sp + 16#64) = ADDR_HOUT ∧
      u.getMem (e.sp + 24#64) = BitVec.ofNat 64 j := by
    simp [hu, Result.toState_getMem, save1.res, memEval, Addr.eval, E.eval, sp, h11, h12, BitVec.add_right_inj]
  have up : u.pc = 0x1c80#64 := rfl
  have u1 : u.getReg .x1 = 0x1d20#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 (savedRead e) ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblk 56 7 save2 rfl (by decide) v (vp.trans rfl) (by
    simp only [Result.obligs, save2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2]
    exact ⟨e.slotOk (k := 16) (by decide) (by decide), e.slotOk (k := 64) (by decide) (by decide),
      e.slotOk (k := 56) (by decide) (by decide), e.slotOk (k := 48) (by decide) (by decide),
      e.slotOk (k := 40) (by decide) (by decide), e.slotOk (k := 32) (by decide) (by decide)⟩)
  set w := save2.res.toState v with hw
  have wr : RegsPreserved work v w := resRegs rfl v
  have wm : MemEqOutside (scratch e) v w := by
    intro z hz
    rw [hw, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [save2.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v2]
    exact stackNe hz 64 (by decide) (by decide)
    exact stackNe hz 56 (by decide) (by decide)
    exact stackNe hz 48 (by decide) (by decide)
    exact stackNe hz 40 (by decide) (by decide)
    exact stackNe hz 32 (by decide) (by decide)
  have wp : w.pc = 0x1c80#64 := rfl
  have w1 : w.getReg .x1 = 0x1d3c#64 := rfl
  have w10 : w.getReg .x10 = ADDR_HOUT := by
    simp only [hw, Result.toState_getReg, save2.res, RegFile.get, E.eval, BinOp.eval, v2, v16]
  have ws : w.getMem (e.sp + 8#64) = s.getReg .x1 ∧ Saved e w a j := by
    rw [show s.getReg .x1 = v.getMem (e.sp + 8#64) from ((vm _).trans us.1).symm]
    have v24 := (vm _).trans us.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hw, Result.toState_getMem, save2.res, memEval, Addr.eval, E.eval, v2, BitVec.add_right_inj, v24,
        ← vx, ← vy, abc, xyz]
  clear_value w
  have sw := (um.trans (memAll vm)).trans wm
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRun wp w10 (by unfold Readable; decide) (keepOut sw mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i,l,m,h,q,r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, ka, ca, hka, hca, st4, tp, tr, tm, tn⟩ := accumRun hj (xp.trans rfl) x2 xs xx xy
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  exact ⟨t, _, _, by simp only [save1.res, save2.res]; omega, by simp only [save1.res, save2.res]; omega, (((st.trans st1).trans st2).trans st3).trans st4, by rw [tp, xm, ws.1],
    join (join (join (join ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmStack

section E1SmPacket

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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

structure Live (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Lv e r s where
  leaf : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)

variable {r : Nat} {s t : MachineState} {c : List Reg}

theorem Live.step (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside hashBufRange s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t :=
  ⟨h.toLv.step hr hm (fun i hi => hc i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)) hg,
    (hr _ (hc _ (by simp))).trans h.leaf⟩

theorem Live.stack (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside (mergeRg e) s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t := by
  have lo := e.lo
  have eq : ∀ a : Word, (a.toNat < 4096 ∨ 4192 ≤ a.toNat) →
      (a.toNat < e.sp.toNat + 8 ∨ e.sp.toNat + 104 ≤ a.toNat) → t.getMem a = s.getMem a := by
    intro a ha hb
    apply hm
    simp only [mergeRg, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exact ha
    exact hb
  refine ⟨⟨⟨(hr _ (hc _ (by simp))).trans h.x2, (hr _ (hc _ (by simp))).trans h.x8, ?_,
    (eq _ (by omega) (by omega)).trans h.ra, h.gp.trans hr (fun _ x => x) hg⟩,
    (hr _ (hc _ (by simp))).trans h.x9, (hr _ (hc _ (by simp))).trans h.x24,
    (hr _ (hc _ (by simp))).trans h.x21, ?_, ?_⟩, (hr _ (hc _ (by simp))).trans h.leaf⟩
  · intro a ha
    have hh := ha (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at hh
    exact (eq _ (ha (4096,4192) (by simp [Env.rg])) (by omega)).trans (h.mem a ha)
  · have := e.slot (k := 104) (by decide)
    exact (eq _ (by omega) (by omega)).trans h.rnd
  · intro d hd
    have := caps_le r
    refine (eq _ ?_ ?_).trans (h.digs _ hd) <;>
      rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)] <;> omega

def Done (e : Env gd p) (r : Nat) (s : MachineState) (nd : Node) : Prop :=
  Live e r s ∧ s.pc = 0x162c#64 ∧ NodeRegs s .x10 .x11 .x12 nd

def ask (gd : PairedVerify.Item) (r ow : Nat) (q : Node × Node) :=
  hQuery (wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2)

structure PacketAt (gd : PairedVerify.Item) (r ow : Nat) (q : Node × Node) (s : MachineState) : Prop where
  x5 : s.getReg .x5 = 0#64
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  buf : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) =
    packet KIND_BGS_LEAF r (bgsWord1 gd.pos.nat 0 ow) (gd.ch.leaf r) 0 0 q.1 q.2 j

structure Args (gd : PairedVerify.Item) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  hdr : s.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0
  l : NodeRegs s .x12 .x13 .x14 q.1
  h : NodeRegs s .x15 .x16 .x17 q.2

variable {ow ow' : Nat} {q : Node × Node}

theorem Args.step (h : Args gd r q s) (hr : RegsPreserved c s t)
    (hc : ∀ i ∈ [Reg.x10,.x12,.x13,.x14,.x15,.x16,.x17], i ∉ c := by decide) : Args gd r q t :=
  ⟨(hr _ (hc _ (by simp))).trans h.hdr, ⟨(hr _ (hc _ (by simp))).trans h.l.1,
    (hr _ (hc _ (by simp))).trans h.l.2.1, (hr _ (hc _ (by simp))).trans h.l.2.2⟩,
    ⟨(hr _ (hc _ (by simp))).trans h.h.1, (hr _ (hc _ (by simp))).trans h.h.2.1,
    (hr _ (hc _ (by simp))).trans h.h.2.2⟩⟩

theorem firstCall (pc : s.pc = Survive.VF_PC_hash_merge_m) (h : Live e r s) (arg : Args gd r q s)
    (word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 ow)) :
    Sim s (ask gd r ow q) 21 1 (fun t a => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT a ∧ PacketAt gd r ow q t ∧ RegsPreserved hashMergeMClob s t) := by
  refine (Survive.Short.hashMergePacket Survive.hashAt Survive.codeAt_VF_hash_merge_m s pc KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 arg.hdr word
    arg.l.1 arg.l.2.1 arg.l.2.2 arg.h.1 arg.h.2.1 arg.h.2.2).conseq le_rfl ?_
  rintro t a c ⟨p, m0,m1,m2,m3,hr,hm,x5,x10,x11,x12,buf,rfl⟩ _
  exact ⟨⟨h.step hr hm, p, ⟨m0,m1,m2,m3⟩, ⟨x5,x10,x11,x12,buf⟩,hr⟩, by simp only [Cost]; constructor <;> omega⟩

theorem secondCall (pc : s.pc = 0x1ea8#64) (h : PacketAt gd r ow q s) :
    Sim s (ask gd r ow q) 1 1 (fun t a => t.pc = 0x1eac#64 ∧ Raw t ADDR_HOUT a ∧
      RegsPreserved [] s t ∧ MemEqOutside hashBufRange s t) := by
  have hf : fetch Survive.verifyImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at Survive.codeAt_VF_sm 154 0x00000073#32 rfl s pc, decode_ecall]
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s = wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2 :=
    hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide) h.buf
  refine (SimRun.of_hash hf h.x5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words s a
  rw [h.x12] at hw
  refine ⟨⟨by rw [writeHash_pc,pc]; rfl, ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,
    writeHash_regsPreserved _ _ _, ?_⟩, by simp [Cost, wireBgsMerge, wireCircuit, mkQuery_blocks]⟩
  intro z hz
  have := hz (0x1000,0x1060) (by simp [hashBufRange])
  apply writeHash_getMem_ne
  all_goals rw [h.x12]; intro eq; have he := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at he; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmPacket

section E1SmCopy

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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

shrincs_block cpAns := symRun { noAlias := true } (scut 143 11) 0x1e7c#64 40
shrincs_block toSyn := symRun {} (scut 155 4) 0x1eac#64 40
shrincs_block exitSyn := symRun {} (scut 159 1) 0x1ebc#64 40

variable {r ow ow' j : Nat} {s : MachineState} {q : Node × Node} {a b : BitVec 256}

theorem stackFar (e : Env gd p) (k : Nat) (hk : k < 144) (z : Word) (hz : z.toNat < 0x200000) :
    z ≠ e.sp + BitVec.ofNat 64 k := by
  intro h
  have := e.lo
  rw [h,e.slot hk] at hz
  omega

theorem copyRun (pc : s.pc = 0x1e7c#64) (h : Live e r s) (ha : Raw s ADDR_HOUT a)
    (buf : PacketAt gd r ow q s) (x26 : s.getReg .x26 = BitVec.ofNat 64 ow') (ho : ow' < 2^16) :
    ∃ t, Steps Survive.verifyImage s 11 11 t ∧ t.pc = 0x1ea8#64 ∧ Live e r t ∧
      t.getReg .x25 = s.getReg .x25 ∧ Raw t (e.sp + 72#64) a ∧ PacketAt gd r ow' q t := by
  have fs := stackFar e
  have st := sblk 143 11 cpAns rfl (by decide) s pc (by
    simp only [Result.obligs, cpAns.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x2,
      buf.x10, buf.x12, BitVec.add_zero]
    repeat' first
      | exact e.slotOk (k := 72) (by decide) (by decide)
      | exact e.slotOk (k := 80) (by decide) (by decide)
      | exact e.slotOk (k := 88) (by decide) (by decide)
      | exact e.slotOk (k := 96) (by decide) (by decide)
      | exact fs 72 (by decide) _ (by decide)
      | exact fs 80 (by decide) _ (by decide)
      | decide
      | constructor)
  set t := cpAns.res.toState s with ht
  have tr : RegsPreserved [.x6,.x7,.x26] s t := resRegs rfl s
  have tm : MemEqOutside (mergeRg e) s t := by
    intro z hz
    have hh := hz (0x1000,0x1060) (by simp [mergeRg])
    have hs := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh hs
    rw [ht, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [cpAns.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h.x2, buf.x10] <;> intro eq <;> rw [eq] at hh hs
    · simp [ADDR_HBUF] at hh
    · rw [e.slot (k := 96) (by decide)] at hs; omega
    · rw [e.slot (k := 88) (by decide)] at hs; omega
    · rw [e.slot (k := 80) (by decide)] at hs; omega
    · rw [e.slot (k := 72) (by decide)] at hs; omega
  have d72 := fs 72 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d80 := fs 80 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d88 := fs 88 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d96 := fs 96 (by decide) (ADDR_HBUF + 8#64) (by decide)
  refine ⟨_, st, rfl, h.stack tr tm, tr _ (by decide), ?_, buf.x5, buf.x10, buf.x11, buf.x12, ?_⟩
  · constructor <;> simp [ht, Result.toState_getMem, cpAns.res, memEval, Addr.eval,
      E.eval, BinOp.eval, h.x2, buf.x10, buf.x12, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd, Ne.symm d72, Ne.symm d80, Ne.symm d88, Ne.symm d96,
      if_true, ha.w0, ha.w1, ha.w2, ha.w3, BitVec.add_right_inj]
  · intro i hi
    have bound : (ADDR_HBUF + BitVec.ofNat 64 (8*i)).toNat < 0x200000 := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
    have addr := word1 gd.pos.nat ow' (lt_trans (posNat_lt gd.pos) (by decide)) ho
    rw [ht, Result.toState_getMem]
    simp only [cpAns.res, memEval, Addr.eval, E.eval, BinOp.eval, h.x2, buf.x10, h.x8, x26,
      BitVec.reduceToNat, Nat.reduceMod, addr, if_neg (fs 72 (by decide) _ bound),
      if_neg (fs 80 (by decide) _ bound), if_neg (fs 88 (by decide) _ bound), if_neg (fs 96 (by decide) _ bound),
      BitVec.add_right_inj, buf.buf i hi]
    have hi1 : BitVec.ofNat 64 (8*i) = 8#64 ↔ i = 1 := by clear * - hi; revert i; decide
    simp only [hi1, packet]
    split_ifs <;> first | rfl | omega

theorem keepSaved {t : MachineState} (hm : MemEqOutside hashBufRange s t) (ha : Raw s (e.sp + 72#64) a) :
    Raw t (e.sp + 72#64) a := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [hashBufRange, List.mem_singleton] at hr; subst hr
      right
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      first
      | rw [e.slot (k := 72) (by decide)]; omega
      | rw [e.slot (k := 80) (by decide)]; omega
      | rw [e.slot (k := 88) (by decide)]; omega
      | rw [e.slot (k := 96) (by decide)]; omega)]
  exact ha.w0
  exact ha.w1
  exact ha.w2
  exact ha.w3

theorem synthEnd (h : Live e r s) (pc : s.pc = 0x1eac#64) (hj : j < 3)
    (x12 : s.getReg .x12 = ADDR_HOUT) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (ha : Raw s (e.sp + 72#64) a) (hb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 153 ∧ c ≤ 201 ∧ Steps Survive.verifyImage s k c t ∧ Done e r t (smSyn (smA j) a b) := by
  have st := sblk 155 4 toSyn rfl (by decide) s pc (by simp [Result.obligs, toSyn.res, Oblig.all])
  set u := toSyn.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have u1 : u.getReg .x1 = 0x1ebc#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := by
    simp only [hu, Result.toState_getReg, toSyn.res, RegFile.get, E.eval, BinOp.eval, h.x2]
  have ul := h.step ur (memAll um)
  obtain ⟨v, ks, cs, hks, hcs, st1, vp, vr, vm, vn⟩ := synRun hj (s := u) rfl ul.x2 u10 x12 x25
    (keepSaved (memAll um) ha) (keepOut (e := e) (memAll um) hb)
  have vm' : MemEqOutside (mergeRg e) u v := by
    intro z hz
    have hh := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh
    apply vm
    intro i hi
    simp only [scratch, List.mem_singleton] at hi
    subst hi; simp only; omega
  rw [u1] at vp
  have st2 := sblk 159 1 exitSyn rfl (by decide) v (vp.trans rfl) (by simp [Result.obligs, exitSyn.res, Oblig.all])
  have tr : RegsPreserved [] v (exitSyn.res.toState v) := resRegs rfl v
  exact ⟨_, _, _, by simp only [toSyn.res, exitSyn.res]; omega, by simp only [toSyn.res, exitSyn.res]; omega, (st.trans st1).trans st2, (ul.stack vr vm').step tr (memAll (resMem rfl v)), rfl, vn⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmCopy

section E1SmLane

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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

shrincs_block sel := symRun {} (scut 130 3) 0x1e48#64 40
shrincs_block pair01 := symRun {} (scut 133 5) 0x1e54#64 40
shrincs_block pair2 := symRun {} (scut 138 2) 0x1e68#64 40
shrincs_block toFirst := symRun {} (scut 140 3) 0x1e70#64 40

variable {s : MachineState} {r j u : Nat} {q : Node × Node}

def ownerPair (s : MachineState) (u j : Nat) : Prop :=
  s.getReg .x7 = BitVec.ofNat 64 (smOwner u (smFst j)) ∧ s.getReg .x26 = BitVec.ofNat 64 (smOwner u (smSnd j))

def selRegs : List Reg := [.x5,.x6,.x7,.x26]

theorem pairRun (pc : s.pc = 0x1e48#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    ∃ t k, k ≤ 8 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1e70#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ownerPair t u j := by
  have st := sblk 130 3 sel rfl (by decide) s pc (by simp [Result.obligs, sel.res, Oblig.all])
  set v := sel.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1e68#64 else 0x1e54#64 := by
    simp only [hv, Result.toState_pc, sel.res, E.eval, CmpOp.eval, x25]
    clear * - hj; revert j; decide
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (u/8) := by
    simp only [hv, Result.toState_getReg, sel.res, RegFile.get, E.eval, BinOp.eval, x22]
    rw [show (63#64 : Word) = BitVec.ofNat 64 (2^6-1) from rfl, bv_and_mask_eq _ 6 (by decide), bv_ofNat_toNat_of_lt (by have := owner_lt gd r; omega), hc]; rfl
  have v25 := (vr _ (by decide)).trans x25
  clear_value v
  split at vp
  · rename_i h
    subst j
    have st1 := sblk 138 2 pair2 rfl (by decide) v vp (by simp [Result.obligs, pair2.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair2.res.toState v) := resRegs rfl v
    refine ⟨_, 5, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair2.res) rfl v z).trans (vm z), ?_⟩
    constructor <;> simp only [Result.toState_getReg, pair2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact bv_ofNat_add (u/8) 384
    exact bv_ofNat_add (u/8) 448
  · rename_i h
    have st1 := sblk 133 5 pair01 rfl (by decide) v vp (by simp [Result.obligs, pair01.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair01.res.toState v) := resRegs rfl v
    refine ⟨_, 8, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair01.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (u/8) + 256#64 = BitVec.ofNat 64 (u/8 + 256) := bv_ofNat_add _ 256
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, pair01.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 0
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 64

theorem synthRaw {v : MachineState} {f g : Nat} (vp : v.pc = 0x1e70#64) (hj : j < 3)
    (h : Live e r v) (arg : Args gd r q v) (x25 : v.getReg .x25 = BitVec.ofNat 64 j)
    (v7 : v.getReg .x7 = BitVec.ofNat 64 f) (v26 : v.getReg .x26 = BitVec.ofNat 64 g)
    (hf : f < 2^16) (hs : g < 2^16) :
    Sim v (do
      let a ← ask gd r f q
      let b ← ask gd r g q
      pure (smSyn (smA j) a b)) 237 2 (Done e r) := by
  have st1 := sblk 140 3 toFirst rfl (by decide) v vp (by simp [Result.obligs, toFirst.res, Oblig.all])
  set w := toFirst.res.toState v with hw
  have wr : RegsPreserved [.x1,.x7,.x11] v w := resRegs rfl v
  have wl := h.step wr (memAll (resMem rfl v))
  have w1 : w.getReg .x1 = 0x1e7c#64 := rfl
  have w11 : w.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 f) := by
    have v8 := h.x8
    simp only [hw, Result.toState_getReg, toFirst.res, RegFile.get, E.eval, BinOp.eval, v7, v8, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) hf
  have wp : w.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value w
  refine Sim.mono (K := (3 + (21 + (11 + (1 + (201 + 0)))))) (B := 1 + (1 + 0)) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st1 3 le_rfl le_rfl ?_
  refine Sim.bind (firstCall wp wl (arg.step wr) w11) ?_
  rintro x a ⟨xl,xp,xa,buf,xr⟩
  rw [w1] at xp
  have x26 := (xr _ (by decide)).trans ((wr _ (by decide)).trans v26)
  have xj := (xr _ (by decide)).trans ((wr _ (by decide)).trans x25)
  obtain ⟨y,st2,yp,yl,y25,ya,yb⟩ := copyRun (xp.trans rfl) xl xa buf x26 hs
  refine Sim.steps st2 11 le_rfl le_rfl (Sim.bind (secondCall yp yb) ?_)
  rintro z b ⟨zp,zb,zr,zm⟩
  obtain ⟨t, ke, ce, hke, hce, st3, done⟩ := synthEnd (yl.step zr zm) zp hj ((zr _ (by decide)).trans yb.x12)
    ((zr _ (by decide)).trans (y25.trans xj)) (keepSaved zm ya) zb
  exact Sim.steps st3 201 (by omega) hce (Sim.pure done)

theorem synthRun (pc : s.pc = 0x1e48#64) (hj : j < 3) (_hu : u < 512)
    (h : Live e r s) (arg : Args gd r q s)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    Sim s (do
      let a ← ask gd r (smOwner u (smFst j)) q
      let b ← ask gd r (smOwner u (smSnd j)) q
      pure (smSyn (smA j) a b)) 245 2 (Done e r) := by
  have hb := smFst_snd j
  have hf : smOwner u (smFst j) < 2^16 := by unfold smOwner; omega
  have hs : smOwner u (smSnd j) < 2^16 := by unfold smOwner; omega
  obtain ⟨v,k,hk,st,vp,vr,vm,v7,v26⟩ := pairRun pc hj x22 x25 hc
  exact Sim.steps st 8 hk hk (synthRaw vp hj (h.step vr (memAll vm)) (arg.step vr) ((vr _ (by decide)).trans x25) v7 v26 hf hs)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmLane

section E1SmMerge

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
variable {gd : PairedVerify.Item} {p : ParsedSig} {e : Env gd p}

shrincs_block toMask := symRun {} (scut 115 5) 0x1e0c#64 40
shrincs_block branchMask := symRun {} (scut 120 1) 0x1e20#64 40
shrincs_block branchLane := symRun {} (scut 121 3) 0x1e24#64 40
shrincs_block rawCall := symRun {} (scut 124 1) 0x1e30#64 40
shrincs_block rawRed := symRun {} (scut 125 2) 0x1e34#64 40
shrincs_block rawRet := symRun {} (scut 127 1) 0x1e3c#64 40
shrincs_block oldCall := symRun {} (scut 128 1) 0x1e40#64 40
shrincs_block oldRed := symRun {} (scut 129 1) 0x1e44#64 40
shrincs_block oldNode := symRun {} ((Survive.CODE_bgs_verify.drop 55).take 2) 0x1624#64 40

structure Ready (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  live : Live e r s
  arg : Args gd r q s
  word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  ow : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)

variable {s t : MachineState} {r : Nat} {q : Node × Node}

def prepRegs : List Reg := [.x1,.x5,.x6,.x7,.x25,.x28,.x29]
theorem Ready.step (h : Ready e r q s) (hr : RegsPreserved prepRegs s t) (hm : ∀ a, t.getMem a = s.getMem a) :
    Ready e r q t :=
  ⟨h.live.step hr (memAll hm), h.arg.step hr, (hr _ (by decide)).trans h.word, (hr _ (by decide)).trans h.ow⟩

theorem plainRun (pc : s.pc = 0x1e40#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (chainNodeOf ans)) 40 1 (Done e r) := by
  have st := sblk 128 1 oldCall rfl (by decide) s pc (by simp [Result.obligs, oldCall.res, Oblig.all])
  set v := oldCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1e44#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (21 + (1 + (2 + (15 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,buf,_⟩
  rw [v1] at wp
  have st1 := sblk 129 1 oldRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, oldRed.res, Oblig.all])
  set u := oldRed.res.toState w
  have ur : RegsPreserved [] w u := resRegs rfl w
  have ul := wl.step ur (memAll (resMem rfl w))
  have st2 := blk 55 2 oldNode rfl (by decide) u rfl (by simp [Result.obligs, oldNode.res, Oblig.all])
  set x := oldNode.res.toState u
  have xr : RegsPreserved [.x1,.x13] u x := resRegs rfl u
  have xl := ul.step xr (memAll (resMem rfl u))
  have x1 : x.getReg .x1 = 0x162c#64 := rfl
  have x12 : x.getReg .x12 = ADDR_HOUT := (xr .x12 (by decide)).trans ((ur .x12 (by decide)).trans buf.x12)
  obtain ⟨y, st3, yp, y1,y2,y3,yr,ym⟩ := Survive.houtNodeChain_specVf Survive.loadAt Survive.codeAt_VF_hout_node_c1 x rfl a x12 rfl wa.w0 wa.w1 wa.w2
  rw [x1] at yp
  exact Sim.steps st1 1 le_rfl le_rfl (Sim.steps st2 2 le_rfl le_rfl (Sim.steps st3 15 (by decide) le_rfl
    (Sim.pure ⟨xl.step yr (memAll ym), yp.trans rfl, y1, y2, y3⟩)))

theorem rawRun (pc : s.pc = 0x1e30#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (mergeNodeOf ans)) 79 1 (Done e r) := by
  have st := sblk 124 1 rawCall rfl (by decide) s pc (by simp [Result.obligs, rawCall.res, Oblig.all])
  set v := rawCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1e34#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (21 + (2 + (54 + (1 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,buf,_⟩
  rw [v1] at wp
  have st1 := sblk 125 2 rawRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, rawRed.res, Oblig.all])
  set x := rawRed.res.toState w
  have xr : RegsPreserved work w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x1e3c#64 := rfl
  obtain ⟨y, st2, yp, yr, ym, yx, _⟩ := redRun (s := x) rfl buf.x12 (by unfold Readable; decide)
    (keepOut (e := e) (memAll xm) wa)
  rw [x1] at yp
  have st3 := sblk 127 1 rawRet rfl (by decide) y (yp.trans rfl) (by simp [Result.obligs, rawRet.res, Oblig.all])
  have tr : RegsPreserved [] y (rawRet.res.toState y) := resRegs rfl y
  have tl := (xl.step yr (memAll ym)).step tr (memAll (resMem rfl y))
  exact Sim.steps st1 2 le_rfl le_rfl (Sim.steps st2 54 (by decide) le_rfl (Sim.steps st3 1 le_rfl le_rfl
    (Sim.pure ⟨tl, rfl, toNode (yx.trans (sm_red a).1)⟩)))

theorem childBits (gd : PairedVerify.Item) (r : Nat) (hl : 2 ≤ r) (hh : r < 14) :
    let ow := gd.owner r
    let lf := gd.ch.leaf r
    ((BitVec.ofNat 64 ow <<< 3 ||| BitVec.ofNat 64 lf) &&& 511#64) = BitVec.ofNat 64 (child r ow lf) ∧
      child r ow lf / 8 = ow % 64 := by
  have he : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hl, hh]
  have hw := owner_lt gd r
  have hf := leaf_lt gd (r := r) (by omega)
  rw [he] at hf
  dsimp only [CodeW.child]
  rw [he, BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega),
    show (511#64 : Word) = BitVec.ofNat 64 (2^9-1) from rfl, bv_and_mask_eq _ _ (by decide),
    bv_ofNat_toNat_of_lt (by omega)]
  constructor
  · congr 1; omega
  · omega

shrincs_block lane1 := symRun {} (qcut 10 4) 0x1c08#64 40
shrincs_block select1 := symRun {} (qcut 14 3) 0x1c18#64 40
shrincs_block pair1a := Survive.follow {} 0x1c24#64 (qcut 17 4) SymState.init [(0x1e60#64,scut 136 2)]
shrincs_block pair1b := symRun {} (qcut 21 3) 0x1c34#64 40

def base1 (ow : Nat) := ow % 32 + 256 * (ow / 256)

theorem base1_eq (ow lf j : Nat) (hl : lf < 16) :
    smOwnerAt 1 (smGroup 1 ow lf) j = base1 ow + 32*j := by
  simp only [smOwnerAt, smGroup, if_true, CodeW.child, show CodeW.roundL 1 = 4 from rfl, base1]
  omega

theorem mask1 : ∀ ow < 512, (BitVec.ofNat 64 ow &&& 287#64) = BitVec.ofNat 64 (base1 ow) ∧
    ((BitVec.ofNat 64 ow >>> 5) &&& 7#64) = BitVec.ofNat 64 (smLaneAt 1 ow) := by decide +kernel

theorem pairRun1 {j : Nat} (pc : s.pc = 0x1c18#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner 1)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ t k, k ≤ 9 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1e70#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smFst j) ∧
      t.getReg .x26 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smSnd j) := by
  have st := qblk 14 3 select1 rfl (by decide) s pc (by simp [Result.obligs, select1.res, Oblig.all])
  set v := select1.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1c34#64 else 0x1c24#64 := by
    simp only [hv, Result.toState_pc, select1.res, E.eval, CmpOp.eval, x25]
    clear * - hj; revert j; decide
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (base1 (gd.owner 1)) := by
    simp only [hv, Result.toState_getReg, select1.res, RegFile.get, E.eval, BinOp.eval, x22]
    exact (mask1 _ (owner_lt gd 1)).1
  have v25 := (vr _ (by decide)).trans x25
  clear_value v
  split at vp
  · rename_i h
    subst j
    have st1 := qblk 21 3 pair1b rfl (by decide) v vp (by simp [Result.obligs, pair1b.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1b.res.toState v) := resRegs rfl v
    refine ⟨_, 6, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1b.res) rfl v z).trans (vm z), ?_, ?_⟩ <;>
      simp only [Result.toState_getReg, pair1b.res, RegFile.get, E.eval, BinOp.eval, v5]
    · exact bv_ofNat_add _ 192
    · exact bv_ofNat_add _ 224
  · rename_i h
    have st1 := Survive.follow_run pair1a (CodeAt.sub nonce_link 17 4 (by decide)) ⟨CodeAt.sub Survive.codeAt_VF_sm 136 2 (by decide),trivial⟩ v vp (by simp [Result.obligs, pair1a.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1a.res.toState v) := resRegs rfl v
    refine ⟨_, 9, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1a.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (base1 (gd.owner 1)) + 128#64 = BitVec.ofNat 64 (base1 (gd.owner 1) + 128) := bv_ofNat_add _ 128
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, pair1a.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 0
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 32

theorem merge1 (pc : s.pc = 0x1c08#64) (h : Ready e 1 q s)
    (hm : smMaskedAt gd.pos.U 1 (child 1 (gd.owner 1) (gd.ch.leaf 1)) = true) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat 1 (gd.owner 1) (gd.ch.leaf 1) q) 250 2 (Done e 1) := by
  have st := qblk 10 4 lane1 rfl (by decide) s pc (by simp [Result.obligs, lane1.res, Oblig.all])
  set w := lane1.res.toState s with hw
  have wh := h.step (t := w) (resRegs rfl s) (resMem rfl s)
  have ho := owner_lt gd 1
  have hl : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
  have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLaneAt 1 (gd.owner 1)) := by
    simp only [hw, Result.toState_getReg, lane1.res, RegFile.get, E.eval, BinOp.eval, h.ow]
    exact (mask1 _ ho).2
  have wp : w.pc = if smLaneAt 1 (gd.owner 1) < 3 then 0x1c18#64 else 0x1e30#64 := by
    simp only [hw, Result.toState_pc, lane1.res, E.eval, CmpOp.eval, BinOp.eval, h.ow, BitVec.reduceToNat, Nat.reduceMod, (mask1 _ ho).2]
    have bound : smLaneAt 1 (gd.owner 1) < 8 := Nat.mod_lt _ (by decide)
    generalize smLaneAt 1 (gd.owner 1) = j at bound ⊢
    clear * - bound; revert j; decide +kernel
  clear_value w
  refine Sim.steps (K := 246) st 4 le_rfl le_rfl ?_
  unfold ftsVerifyMergeM smExtraAt
  split at wp
  · rename_i hj
    simp only [hm, hj, decide_true, Bool.and_self, if_true, base1_eq _ _ _ hl]
    obtain ⟨v,k,hk,st1,vp,vr,vm,v7,v26⟩ := pairRun1 wp hj wh.ow w25
    refine Sim.steps (K := 237) st1 9 hk hk ?_
    have hb := smFst_snd (smLaneAt 1 (gd.owner 1))
    exact synthRaw vp hj (wh.live.step vr (memAll vm)) (wh.arg.step vr)
      ((vr _ (by decide)).trans w25) v7 v26 (by unfold base1; omega) (by unfold base1; omega)
  · rename_i hj
    simp only [hm,hj,decide_false,Bool.and_false,Bool.false_eq_true,if_false,if_true]
    exact (rawRun wp wh).mono (by decide) (by decide) (fun _ _ x => x)


theorem dispatch (hr : r < 14) (pc : s.pc = 0x1e0c#64) (h : Ready e r q s) :
    ∃ t k, k ≤ 39 ∧ Steps Survive.verifyImage s k k t ∧ Ready e r q t ∧
      t.pc = if smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r)) then
        (if r = 1 then 0x1c08#64 else 0x1e24#64) else 0x1e40#64 := by
  have st := sblk 115 5 toMask rfl (by decide) s pc (by simp [Result.obligs, toMask.res, Oblig.all])
  set v := toMask.res.toState s with hv
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  obtain ⟨u,n,hn,z,same,up⟩ := routeStart hr (s := v) rfl vh.live.toLv
  have uh := vh.step (z.regs.mono (by decide)) z.mem
  by_cases zero : r = 0
  · subst r
    exact ⟨u,5+n,by omega,st.trans z.run,uh,by simpa [smMaskedAt,smMasks] using up⟩
  rw [if_neg zero] at up
  have u5 : 2 ≤ r → u.getReg .x5 = BitVec.ofNat 64 (child r (gd.owner r) (gd.ch.leaf r)) := by
    intro hl
    simp only [same,hv,Result.toState_getReg,toMask.res,RegFile.get,E.eval,BinOp.eval,h.ow,h.live.leaf]
    exact (childBits gd r hl hr).1
  have u6 : u.getReg .x6 = BitVec.ofNat 64 r := (same _).trans h.live.x9
  have u1 : u.getReg .x1 = 0x1e20#64 := same _
  have one : r = 1 → ((u.getReg .x22 <<< 4 ||| u.getReg .x23) &&& 511#64) =
      BitVec.ofNat 64 (child r (gd.owner r) (gd.ch.leaf r)) := by
    intro eq
    subst r
    have ho := owner_lt gd 1
    have hl : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
    rw [uh.ow,uh.live.leaf,BitVec.or_comm,bv_or_shift_eq_add (by omega) (by decide) (by omega),
      show (511#64 : Word) = BitVec.ofNat 64 (2^9-1) from rfl,bv_and_mask_eq _ _ (by decide),
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [CodeW.child,show CodeW.roundL 1 = 4 from rfl]; congr 1; omega
  obtain ⟨w,m,hm,z',wp,w5⟩ := routeRun (j := child r (gd.owner r) (gd.ch.leaf r)) hr (by omega) (Nat.mod_lt _ (by decide : 0 < 512))
    up u1 uh.live.toLv u6 u5 one
  have wh := uh.step (z'.regs.mono (by decide)) z'.mem
  have start := (st.trans z.run).trans z'.run
  unfold maskPC at wp
  split at wp
  · rename_i eq
    obtain ⟨hit,eq⟩ := Bool.and_eq_true_iff.mp eq
    exact ⟨w,5+n+m,by omega,start,wh,by rw [if_pos hit,if_pos (of_decide_eq_true eq)]; exact wp⟩
  · rename_i eq
    have st2 := sblk 120 1 branchMask rfl (by decide) w wp (by simp [Result.obligs,branchMask.res,Oblig.all])
    refine ⟨_,5+n+m+1,by omega,start.trans st2,wh.step (resRegs rfl w) (resMem rfl w),?_⟩
    simp only [Result.toState_pc,branchMask.res,E.eval,CmpOp.eval,w5]
    cases hit : smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r))
    · rfl
    · have ne : r ≠ 1 := by intro e; exact eq (by rw [hit]; simp [e])
      rw [if_pos rfl,if_neg ne]; rfl

theorem mergeRun (hr : r < 14) (pc : s.pc = 0x1e0c#64) (h : Ready e r q s) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q) 289 2 (Done e r) := by
  obtain ⟨v,k,hk,st,vh,vp⟩ := dispatch hr pc h
  refine Sim.steps (K := 250) st 39 hk hk ?_
  split at vp
  · rename_i hm
    by_cases he : r = 1
    · subst r
      exact merge1 (by simpa using vp) vh hm
    rw [if_neg he] at vp
    have lo : 2 ≤ r := by
      by_contra g
      have z : r = 0 := by omega
      simp [z,smMaskedAt,smMasks] at hm
    refine Sim.mono (K := 248) (B := 2) ?_ (by decide) le_rfl (fun _ _ h => h)
    unfold ftsVerifyMergeM smExtraAt
    simp only [smLaneAt,smOwnerAt,smGroup,if_neg he,Nat.add_zero,hm]
    have st1 := sblk 121 3 branchLane rfl (by decide) v vp (by simp [Result.obligs, branchLane.res, Oblig.all])
    set w := branchLane.res.toState v with hw
    have wh := vh.step (t := w) (resRegs rfl v) (resMem rfl v)
    have hl := owner_lt gd r
    have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLane (gd.owner r)) := by
      simp only [hw, Result.toState_getReg, branchLane.res, RegFile.get, E.eval, BinOp.eval, vh.ow, BitVec.reduceToNat, Nat.reduceMod]
      exact bv_shr_ofNat_eq _ 6 (by omega)
    have wp : w.pc = if smLane (gd.owner r) < 3 then 0x1e48#64 else 0x1e30#64 := by
      simp only [hw, Result.toState_pc, branchLane.res, E.eval, CmpOp.eval, BinOp.eval, vh.ow,
        BitVec.reduceToNat, Nat.reduceMod, bv_shr_ofNat_eq _ 6 (by omega : gd.owner r < 2^64)]
      have bound : smLane (gd.owner r) < 8 := by unfold smLane; omega
      change (if ((if (BitVec.ofNat 64 (smLane (gd.owner r))).ult 3#64 then 1#64 else 0#64) != 0#64)
        then 0x1e48#64 else 0x1e30#64) = _
      generalize smLane (gd.owner r) = j at bound ⊢
      clear * - bound; revert j; decide
    clear_value w
    refine Sim.steps (K := 245) st1 3 le_rfl le_rfl ?_
    split at wp
    · rename_i hj
      simp only [hj, decide_true, Bool.and_self, if_true]
      exact synthRun wp hj (Nat.mod_lt _ (by decide : 0 < 512)) wh.live wh.arg wh.ow w25 (childBits gd r lo hr).2
    · rename_i hj
      simp only [hj, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact (rawRun wp wh).mono (by decide) (by decide) (fun _ _ x => x)
  · rename_i hm
    unfold ftsVerifyMergeM smExtraAt
    have hn := Bool.eq_false_iff.mpr hm
    simp only [hn,Bool.false_and,Bool.false_eq_true,if_false]
    exact (plainRun vp vh).mono (by decide) (by decide) (fun _ _ x => x)

theorem mergeRun_survive : MergeSpec := by
  intro gd p e r q s hr pc lv leaf hdr a b word ow
  exact (mergeRun (e := e) (q := q) hr pc ⟨⟨lv,leaf⟩,⟨hdr,a,b⟩,word,ow⟩).mono
    le_rfl le_rfl (fun _ _ h => ⟨h.1.toLv,h.1.leaf,h.2⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmMerge
