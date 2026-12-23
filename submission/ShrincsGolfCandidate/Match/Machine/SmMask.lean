-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

def maskRegs : List Reg := [.x3,.x5,.x6,.x7,.x28,.x29]

shrincs_block ma0 := symRun {} (scut 0 3) 0x1d3c#64 40
shrincs_block ma1 := symRun {} (scut 3 3) 0x1d48#64 40
shrincs_block ma2a := symRun {} (scut 6 1) 0x1d54#64 40
shrincs_block maSub := symRun {} (scut 11 8) 0x1d68#64 40
shrincs_block ma2b := symRun {} (scut 7 2) 0x1d58#64 40
shrincs_block ma3 := symRun {} (scut 9 2) 0x1d60#64 40
shrincs_block ma4 := symRun {} (scut 19 2) 0x1d88#64 40
shrincs_block ma5 := symRun {} (scut 21 2) 0x1d90#64 40
shrincs_block ma6 := symRun {} (scut 23 1) 0x1d98#64 40
shrincs_block ma7 := symRun {} (scut 24 1) 0x1d9c#64 40

def CODE_nonce_merge_p6e : List (BitVec 32) := [
  0x000022b7#32, 0x00341393#32, 0x007282b3#32, 0xa202b383#32, 0x02139393#32, 0x00736333#32, 0x00653023#32, 0xe85ff06f#32,
  0x00137293#32, 0x0a028063#32, 0x005b5c93#32, 0x007cfc93#32, 0x003cb293#32, 0x24028063#32, 0x11fb7293#32, 0x00200313#32,
  0x006c8c63#32, 0x06028393#32, 0x005c9313#32, 0x08028d13#32, 0x006d0d33#32, 0x2600006f#32, 0x0c028393#32, 0x0e028d13#32,
  0x2540006f#32]

theorem nonce_link : CodeAt Survive.verifyImage Survive.VF_PC_nonce_merge CODE_nonce_merge_p6e := by
  have h := CodeAt.sub Survive.codeAt_routines 768 25 (by rw [Survive.routineWords_length]; decide)
  rw [show (Survive.routineWords.drop 768).take 25 = CODE_nonce_merge_p6e by decide +kernel] at h
  exact h

abbrev qcut (off n : Nat) := (CODE_nonce_merge_p6e.drop off).take n

theorem qblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (qcut off n) pc fuel = some r) (hp : pc = Survive.VF_PC_nonce_merge + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_nonce_merge_p6e.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub nonce_link off n hl) s hpc ho

shrincs_block special := symRun {} (qcut 8 2) 0x1cf8#64 40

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
    (vp : v.pc = 0x1d54#64) (v1 : v.getReg .x1 = 0x1f3c#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 15 ∧ Steps Survive.verifyImage v n n z ∧ z.pc = 0x1f3c#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2a := sblk 6 1 ma2a rfl (by decide) v vp (by simp [Result.obligs, ma2a.res, Oblig.all])
  set w0 := ma2a.res.toState v with hw0
  have w0r : RegsPreserved maskRegs v w0 := resRegs rfl v
  have w0m : ∀ a, w0.getMem a = v.getMem a := resMem rfl v
  have stSub := sblk 11 8 maSub rfl (by decide) w0 rfl (by simp [Result.obligs, maSub.res, Oblig.all])
  set w1 := maSub.res.toState w0 with hw1
  have w1r : RegsPreserved maskRegs w0 w1 := resRegs rfl w0
  have w1m : ∀ a, w1.getMem a = w0.getMem a := resMem rfl w0
  have w1p : w1.pc = 0x1d58#64 := by
    simp only [hw1, Result.toState_pc, maSub.res, E.eval, BinOp.eval, hw0, Result.toState_getReg, ma2a.res, RegFile.get]; rfl
  have st2b := sblk 7 2 ma2b rfl (by decide) w1 w1p (by simp [Result.obligs, ma2b.res, Oblig.all])
  set w := ma2b.res.toState w1 with hw
  have wr : RegsPreserved maskRegs v w := maskJoin (maskJoin w0r w1r) (resRegs rfl w1)
  have wm : ∀ a, w.getMem a = v.getMem a := fun a => (resMem (r := ma2b.res) rfl w1 a).trans ((w1m a).trans (w0m a))
  have st2 : Steps Survive.verifyImage v 11 11 w := (st2a.trans stSub).trans st2b
  have w0_5 : w0.getReg .x5 = BitVec.ofNat 64 t := v5
  have w0_6 : w0.getReg .x6 = BitVec.ofNat 64 ((r-2)%4) := v6
  have w1_6 : w1.getReg .x6 = BitVec.ofNat 64 ((r-2)%4) := w0_6
  have wp : w.pc = if smRest r = 3 then 0x1d60#64 else 0x1d88#64 := by
    simp only [hw, Result.toState_pc, ma2b.res, E.eval, BinOp.eval, CmpOp.eval, w1_6]
    clear * - hr; revert r; decide +kernel
  have w1_ret := (wr .x1 (by decide)).trans v1
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2b.res, RegFile.get, E.eval, BinOp.eval, hw1, maSub.res, w0_5]; rfl
  have w29 : w.getReg .x29 = testW (BitVec.ofNat 64 t &&& 7#64) 3#64 := by
    simp only [hw, Result.toState_getReg, ma2b.res, RegFile.get, E.eval, BinOp.eval, hw1, maSub.res, w0_5]; rfl
  clear_value w w1 w0
  split at wp
  · rename_i h
    have sl := sblk 9 2 ma3 rfl (by decide) w wp (by simp [Result.obligs, ma3.res, Oblig.all])
    set w3 := ma3.res.toState w
    have st4 := sblk 19 2 ma4 rfl (by decide) w3 rfl (by simp [Result.obligs, ma4.res, Oblig.all])
    refine ⟨_, 15, by decide, (st2.trans sl).trans st4, ?_, maskJoin (maskJoin wr (resRegs rfl w)) (resRegs rfl w3),
      fun z => (resMem (r := ma4.res) rfl w3 z).trans ((resMem (r := ma3.res) rfl w z).trans (wm z)), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w3, Result.toState_getReg, ma3.res, RegFile.get, w1_ret]; rfl
    · simp only [Result.toState_getReg, ma4.res, ma3.res, w3, RegFile.get, E.eval, BinOp.eval, w7, w29, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := sblk 19 2 ma4 rfl (by decide) w wp (by simp [Result.obligs, ma4.res, Oblig.all])
    refine ⟨_, 13, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w1_ret]; rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x1d48#64) (u1 : u.getReg .x1 = 0x1f3c#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 18 ∧ Steps Survive.verifyImage u n n z ∧ z.pc = 0x1f3c#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblk 3 3 ma1 rfl (by decide) u up (by simp [Result.obligs, ma1.res, Oblig.all])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x1d90#64 else 0x1d54#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v1 := (vr .x1 (by decide)).trans u1
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have sy := sblk 21 2 ma5 rfl (by decide) v vp (by simp [Result.obligs, ma5.res, Oblig.all])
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
    (up : u.pc = 0x1d98#64) (ra : u.getReg .x1 = 0x1f3c#64)
    (x6 : u.getReg .x6 = BitVec.ofNat 64 r + 18446744073709551614#64) :
    ∃ z n, n ≤ 4 ∧ Steps Survive.verifyImage u n n z ∧ z.pc = (if r = 1 then 0x1d00#64 else 0x1f3c#64) ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
    have sn := sblk 23 1 ma6 rfl (by decide) u up (by simp [Result.obligs, ma6.res, Oblig.all])
    have sq := qblk 8 2 special rfl (by decide) (ma6.res.toState u) rfl (by simp [Result.obligs, special.res, Oblig.all])
    let v := special.res.toState (ma6.res.toState u)
    have vr : RegsPreserved maskRegs u v := maskJoin (resRegs rfl u) (resRegs rfl _)
    have vm : ∀ a, v.getMem a = u.getMem a := fun a => (resMem (r := special.res) rfl _ a).trans (resMem (r := ma6.res) rfl u a)
    have v1 : v.getReg .x1 = 0x1f3c#64 := (vr _ (by decide)).trans ra
    have vp : v.pc = if r = 1 then 0x1d00#64 else 0x1d9c#64 := by
      simp only [v, Result.toState_pc, special.res, E.eval, BinOp.eval, CmpOp.eval, Result.toState_getReg, ma6.res, RegFile.get, x6]
      clear * - hr mid; revert r; decide +kernel
    have v5 : v.getReg .x5 = flag (smMasked r t) := by
      rw [show smMasked r t = decide (r = 1) by simp [smMasked]; omega]
      simp only [v, Result.toState_getReg, special.res, RegFile.get, E.eval, BinOp.eval, ma6.res, x6]
      clear * - hr mid; revert r; decide +kernel
    have sv : Steps Survive.verifyImage u 3 3 v := sn.trans sq
    clear_value v
    split at vp
    · rename_i h
      exact ⟨v,3,by decide,sv,by rw [if_pos h, vp],vr,vm,v5⟩
    · rename_i h
      have ret := sblk 24 1 ma7 rfl (by decide) v vp (by simp [Result.obligs, ma7.res, Oblig.all])
      refine ⟨_,4,by decide,sv.trans ret,?_,maskJoin vr (resRegs rfl v),
        fun z => (resMem (r := ma7.res) rfl v z).trans (vm z),v5⟩
      simp only [Result.toState_pc, ma7.res, E.eval, BinOp.eval, v1, if_neg h]; rfl

theorem maskRun {s : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (pc : s.pc = 0x1d3c#64) (ra : s.getReg .x1 = 0x1f3c#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 21 ∧ Steps Survive.verifyImage s n n z ∧ z.pc = (if r = 1 then 0x1d00#64 else 0x1f3c#64) ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblk 0 3 ma0 rfl (by decide) s pc (by simp [Result.obligs, ma0.res, Oblig.all])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x1d48#64 else 0x1d98#64 := by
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

def routeCode := (Survive.helperWords.drop 105).take 25
theorem route_link : CodeAt Survive.verifyImage Survive.VF_PC_mask routeCode :=
  CodeAt.sub Survive.codeAt_helpers 105 25 (by rw [Survive.helperWords_length])
abbrev route (off n : Nat) := (routeCode.drop off).take n

theorem route_block (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (route off n) pc fuel = some r)
    (hp : pc = Survive.VF_PC_mask + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ 25)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub route_link off n (by
    simp only [routeCode,List.length_take,List.length_drop,Survive.helperWords_length]; omega)) s hpc ho

shrincs_block mz := symRun {} (route 0 1) 0x27b4#64 40
shrincs_block mu := symRun {} (route 1 4) 0x27b8#64 40
shrincs_block mr := symRun {} (route 5 2) 0x27c8#64 40
shrincs_block mr1 := symRun {} (route 7 3) 0x27d0#64 40
shrincs_block maddr := symRun {} (route 10 3) 0x27dc#64 40
shrincs_block mclassCall := symRun {} (route 14 1) 0x27ec#64 40
shrincs_block mclassPack := symRun {} (route 15 4) 0x27f0#64 40
shrincs_block mtest := symRun {} (route 19 3) 0x2800#64 40
shrincs_block mok := symRun {} (route 22 2) 0x280c#64 40
shrincs_block mret := symRun {} (route 24 1) 0x2814#64 40

theorem routeLoad {s : MachineState} {r : Nat} (hr : r < 14) (pc : s.pc = 0x27dc)
    (x9 : s.getReg .x9 = BitVec.ofNat 64 r) (fr : Fr e s) :
    ∃ t, Steps Survive.verifyImage s 4 4 t ∧ t.pc = 0x27ec ∧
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

theorem routeClass {s : MachineState} {j : Nat} (hj : j < 512) (pc : s.pc = 0x27ec)
    (x5 : s.getReg .x5 = BitVec.ofNat 64 j) :
    ∃ t, Steps Survive.verifyImage s 13 13 t ∧ t.pc = 0x2800 ∧
      RegsPreserved [.x3,.x7,.x28,.x29] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (smClass j) := by
  have st0 := route_block 14 1 mclassCall rfl (by decide) s pc trivial
  set u0 := mclassCall.res.toState s
  have r0 : RegsPreserved [.x3] s u0 := resRegs rfl s
  have st1 := sblk 11 8 maSub rfl (by decide) u0 rfl trivial
  set u1 := maSub.res.toState u0
  have r1 : RegsPreserved [.x7,.x28,.x29] u0 u1 := resRegs rfl u0
  have u1p : u1.pc = 0x27f0#64 := by
    change u0.getReg .x3 &&& ~~~1#64 = _; rw [show u0.getReg .x3 = 0x27f0#64 from rfl]; decide
  have st2 := route_block 15 4 mclassPack rfl (by decide) u1 u1p trivial
  have r2 : RegsPreserved [.x7] u1 (mclassPack.res.toState u1) := resRegs rfl u1
  have rAll : RegsPreserved [.x3,.x7,.x28,.x29] s (mclassPack.res.toState u1) :=
    (r0.trans (c := [.x3,.x7,.x28,.x29]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  have u0_5 : u0.getReg .x5 = BitVec.ofNat 64 j := x5
  refine ⟨_,(st0.trans st1).trans st2,rfl,rAll,fun _ => rfl,?_⟩
  simp only [Result.toState_getReg,mclassPack.res,u1,maSub.res,RegFile.get,E.eval,BinOp.eval,u0_5]
  clear * - hj
  revert j
  decide +kernel

theorem routeTest {s : MachineState} {j r : Nat} (hr : r < 14) (pc : s.pc = 0x2800)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 ((smMasks 32).getD r 0))
    (x7 : s.getReg .x7 = BitVec.ofNat 64 (smClass j)) :
    ∃ t, Steps Survive.verifyImage s 3 3 t ∧
      t.pc = (if smMaskedAt 32 r j then 0x280c else 0x2814) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = flag (smMaskedAt 32 r j) := by
  have st := route_block 19 3 mtest rfl (by decide) s pc trivial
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
  if b && decide (r = 1) then 0x1d00 else 0x1f3c

theorem wideEnd {s : MachineState} {r : Nat} {b : Bool} (hr : r < 14)
    (pc : s.pc = if b then 0x280c else 0x2814) (ra : s.getReg .x1 = 0x1f3c#64)
    (x9 : s.getReg .x9 = BitVec.ofNat 64 r) (x5 : s.getReg .x5 = flag b) :
    ∃ t n, n ≤ 3 ∧ RouteStep s t n ∧ t.pc = maskPC r b ∧ t.getReg .x5 = flag b := by
  have ret (u : MachineState) (up : u.pc = 0x2814#64) (ur : u.getReg .x1 = 0x1f3c#64) :
      ∃ t, RouteStep u t 1 ∧ t.pc = 0x1f3c#64 ∧ t.getReg .x5 = u.getReg .x5 := by
    have st := route_block 24 1 mret rfl (by decide) u up trivial
    refine ⟨_,⟨st,resRegs rfl u,resMem rfl u⟩,?_,rfl⟩
    simp only [Result.toState_pc,mret.res,E.eval,BinOp.eval,ur]; rfl
  cases b with
  | false =>
    obtain ⟨t,a,p,g⟩ := ret s pc ra
    exact ⟨t,1,by decide,a,p,g.trans x5⟩
  | true =>
    have st := route_block 22 2 mok rfl (by decide) s pc trivial
    let u := mok.res.toState s
    have a : RouteStep s u 2 := ⟨st,resRegs rfl s,resMem rfl s⟩
    have up : u.pc = if r = 1 then 0x1d00#64 else 0x2814#64 := by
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
    (pc : s.pc = 0x27dc) (ra : s.getReg .x1 = 0x1f3c#64)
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

theorem routeStart {s : MachineState} {r : Nat} (hr : r < 14) (pc : s.pc = 0x27b4)
    (lv : Lv e r s) :
    ∃ t n, n ≤ 1 ∧ RouteStep s t n ∧ (∀ j, t.getReg j = s.getReg j) ∧
      t.pc = (if r = 0 then 0x1f5c else 0x27b8) := by
  have st := route_block 0 1 mz rfl (by decide) s pc trivial
  let u := mz.res.toState s
  have z : RouteStep s u 1 := ⟨st,resRegs rfl s,resMem rfl s⟩
  have p : u.pc = if r = 0 then 0x1f5c#64 else 0x27b8#64 := by
    simp only [u,Result.toState_pc,mz.res,E.eval,CmpOp.eval,lv.x9]
    clear * - hr; revert r; decide +kernel
  have same : ∀ j, u.getReg j = s.getReg j := fun j => (resRegs (clob := []) (r := mz.res) rfl s) j (by simp)
  exact ⟨u,1,le_rfl,z,same,p⟩

theorem wideEnter {s : MachineState} {r j : Nat} (hr : r < 14) (lo : 0 < r)
    (pc : s.pc = 0x27c8) (lv : Lv e r s)
    (x5 : 2 ≤ r → s.getReg .x5 = BitVec.ofNat 64 j)
    (bits : r = 1 → ((s.getReg .x22 <<< 4 ||| s.getReg .x23) &&& 511#64) = BitVec.ofNat 64 j) :
    ∃ t n, n ≤ 5 ∧ RouteStep s t n ∧ t.pc = 0x27dc ∧ t.getReg .x5 = BitVec.ofNat 64 j := by
  have st := route_block 5 2 mr rfl (by decide) s pc trivial
  let u := mr.res.toState s
  have a : RouteStep s u 2 := ⟨st,resRegs rfl s,resMem rfl s⟩
  have up : u.pc = if r = 1 then 0x27d0#64 else 0x27dc#64 := by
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
    (pc : s.pc = 0x27b8) (ra : s.getReg .x1 = 0x1f3c#64)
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
  have up : u.pc = if gd.pos.U = 16 then 0x1d3c#64 else 0x27c8#64 := by
    simp only [u,Result.toState_pc,mu.res,E.eval,CmpOp.eval,BinOp.eval]
    have range : gd.pos.uLog = 4 ∨ gd.pos.uLog = 5 ∨ gd.pos.uLog = 6 := by
      unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
    unfold HTPos.U
    change s.getMem 4376#64 = _ at log
    simp only [log]
    rcases range with h|h|h <;> simp only [h] <;> rfl
  have u5 : 2 ≤ r → u.getReg .x5 = BitVec.ofNat 64 j := x5
  have u6 : u.getReg .x6 = BitVec.ofNat 64 r := x6
  have u1 : u.getReg .x1 = 0x1f3c#64 := ra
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
