import ShrincsGolfCandidate.Match.Machine.SmRun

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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

def maskRegs : List Reg := [.x5,.x6,.x7,.x28]

shrincs_block ma0 := symRun {} (scut 0 3) 0x2730#64 40
shrincs_block ma1 := symRun {} (scut 3 3) 0x273c#64 40
shrincs_block ma2 := symRun {} (scut 6 7) 0x2748#64 40
shrincs_block ma3 := symRun {} (scut 13 5) 0x2764#64 40
shrincs_block ma4 := symRun {} (scut 16 2) 0x2770#64 40
shrincs_block ma5 := symRun {} (scut 18 2) 0x2778#64 40
shrincs_block ma6 := symRun {} (scut 20 1) 0x2780#64 40
shrincs_block ma7 := symRun {} (scut 21 1) 0x2784#64 40

abbrev qcut (off n : Nat) := (CODE_nonce_merge.drop off).take n

theorem qblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (qcut off n) pc fuel = some r) (hp : pc = VF_PC_nonce_merge + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_nonce_merge.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_VF_nonce_merge off n hl) s hpc ho

shrincs_block special := symRun {} (qcut 8 2) 0x26ec#64 40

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
    (vp : v.pc = 0x2748#64) (v1 : v.getReg .x1 = 0x2958#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 12 ∧ Steps verifyImage v n n z ∧ z.pc = 0x2958#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := sblk 6 7 ma2 rfl (by decide) v vp (by simp [Result.obligs, ma2.res, Oblig.all])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved maskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x2764#64 else 0x2770#64 := by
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
    (up : u.pc = 0x273c#64) (u1 : u.getReg .x1 = 0x2958#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 15 ∧ Steps verifyImage u n n z ∧ z.pc = 0x2958#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblk 3 3 ma1 rfl (by decide) u up (by simp [Result.obligs, ma1.res, Oblig.all])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x2778#64 else 0x2748#64 := by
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

theorem maskEdge {u : MachineState} {r : Nat} (t : Nat) (hr : r < 15) (mid : ¬ (2 ≤ r ∧ r < 14))
    (up : u.pc = 0x2780#64) (ra : u.getReg .x1 = 0x2958#64)
    (x6 : u.getReg .x6 = BitVec.ofNat 64 r + 18446744073709551614#64) :
    ∃ z n, n ≤ 4 ∧ Steps verifyImage u n n z ∧ z.pc = (if r = 1 then 0x26f4#64 else 0x2958#64) ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
    have sn := sblk 20 1 ma6 rfl (by decide) u up (by simp [Result.obligs, ma6.res, Oblig.all])
    have sq := qblk 8 2 special rfl (by decide) (ma6.res.toState u) rfl (by simp [Result.obligs, special.res, Oblig.all])
    let v := special.res.toState (ma6.res.toState u)
    have vr : RegsPreserved maskRegs u v := maskJoin (resRegs rfl u) (resRegs rfl _)
    have vm : ∀ a, v.getMem a = u.getMem a := fun a => (resMem (r := special.res) rfl _ a).trans (resMem (r := ma6.res) rfl u a)
    have v1 : v.getReg .x1 = 0x2958#64 := (vr _ (by decide)).trans ra
    have vp : v.pc = if r = 1 then 0x26f4#64 else 0x2784#64 := by
      simp only [v, Result.toState_pc, special.res, E.eval, BinOp.eval, CmpOp.eval, Result.toState_getReg, ma6.res, RegFile.get, x6]
      clear * - hr mid; revert r; decide +kernel
    have v5 : v.getReg .x5 = flag (smMasked r t) := by
      rw [show smMasked r t = decide (r = 1) by simp [smMasked]; omega]
      simp only [v, Result.toState_getReg, special.res, RegFile.get, E.eval, BinOp.eval, ma6.res, x6]
      clear * - hr mid; revert r; decide +kernel
    have sv : Steps verifyImage u 3 3 v := sn.trans sq
    clear_value v
    split at vp
    · rename_i h
      exact ⟨v,3,by decide,sv,by rw [if_pos h, vp],vr,vm,v5⟩
    · rename_i h
      have ret := sblk 21 1 ma7 rfl (by decide) v vp (by simp [Result.obligs, ma7.res, Oblig.all])
      refine ⟨_,4,by decide,sv.trans ret,?_,maskJoin vr (resRegs rfl v),
        fun z => (resMem (r := ma7.res) rfl v z).trans (vm z),v5⟩
      simp only [Result.toState_pc, ma7.res, E.eval, BinOp.eval, v1, if_neg h]; rfl

theorem maskRun {s : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (pc : s.pc = 0x2730#64) (ra : s.getReg .x1 = 0x2958#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 18 ∧ Steps verifyImage s n n z ∧ z.pc = (if r = 1 then 0x26f4#64 else 0x2958#64) ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblk 0 3 ma0 rfl (by decide) s pc (by simp [Result.obligs, ma0.res, Oblig.all])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x273c#64 else 0x2780#64 := by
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

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
