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
  lo : 0x630000 ≤ sp.toNat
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

abbrev tcut (off n : Nat) := (NAT_CODE_smRow.drop off).take n

theorem tblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (tcut off n) pc fuel = some r) (hp : pc = 0x2a9c#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_smRow.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_NAT_smRow off n hl) s hpc ho

abbrev rcut (off n : Nat) := (NAT_CODE_rowTail.drop off).take n

theorem rblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (rcut off n) pc fuel = some r) (hp : pc = 0x1d54#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_rowTail.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_NAT_rowTail off n hl) s hpc ho

abbrev ycut (off n : Nat) := (NAT_CODE_htStub14.drop off).take n

theorem yblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (ycut off n) pc fuel = some r) (hp : pc = 0x21a0#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_htStub14.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub (codeAt_NAT_htStub14) off n hl) s hpc ho

abbrev gcut (off n : Nat) := (NAT_CODE_htStub8.drop off).take n

theorem gblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (gcut off n) pc fuel = some r) (hp : pc = 0x21d8#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_htStub8.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub (codeAt_NAT_htStub8) off n hl) s hpc ho

abbrev mcut (off n : Nat) := (((NAT_CODE_ms_search.drop 353).take 8).drop off).take n

theorem mblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (mcut off n) pc fuel = some r) (hp : pc = 0x18fc#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ ((NAT_CODE_ms_search.drop 353).take 8).length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub (codeAt_NAT_ms_search.piece 353 8 (by decide)) off n hl) s hpc ho

abbrev ccut28 (off n : Nat) := (((NAT_CODE_coefs.drop 0).take 80).drop off).take n

theorem cblk28 (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (ccut28 off n) pc fuel = some r) (hp : pc = 0x1fd8#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ ((NAT_CODE_coefs.drop 0).take 80).length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub (codeAt_NAT_coefs.piece 0 80 (by decide)) off n hl) s hpc ho

abbrev zcut (off n : Nat) := (NAT_CODE_hlStub3.drop off).take n

theorem zblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (zcut off n) pc fuel = some r) (hp : pc = 0x2194#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_hlStub3.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub (codeAt_NAT_hlStub3) off n hl) s hpc ho

abbrev fcut (off n : Nat) := (NAT_CODE_final.drop off).take n

theorem fblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (fcut off n) pc fuel = some r) (hp : pc = 0x258c#64 + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ NAT_CODE_final.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_NAT_final off n hl) s hpc ho

/-- A block of any native routine `code` at `b` (PR 898 port: the `SG_row` stubs and moved fragments). -/
theorem gblkAt {code : List (BitVec 32)} {b : Word} (hc : CodeAt emuSignImage b code) (off n : Nat) {pc : Word}
    {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg ((code.drop off).take n) pc fuel = some r) (hp : pc = b + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ code.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub hc off n hl) s hpc ho

private theorem workJoin {s t u : MachineState} (st : RegsPreserved work s t)
    (tu : RegsPreserved work t u) : RegsPreserved work s u :=
  st.trans tu (by decide) (by decide)

shrincs_block redRet := symRun {} NAT_CODE_redRet 0x1d9c#64 40
shrincs_block sr :=  symRun {} (scut 0 31) 0x2ac0#64 40

theorem redRun {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x2ac0#64)
    (h10 : s.getReg .x10 = ptr) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, Steps emuSignImage s 38 56 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a ∧ t.getReg .x7 = 135#64 := by
  have st := sblk 0 31 sr rfl (by decide) s pc (by
    simp only [Result.obligs, sr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ok)
  have st2 := symRun_sound redRet codeAt_NAT_redRet (sr.res.toState s) rfl trivial
  refine ⟨_, st.trans st2, ?_, workJoin (resRegs rfl s) (resRegs rfl _), fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, Result.toState_getReg, redRet.res, RegFile.get, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  rotate_left 2
  · simp only [Result.toState_getReg, redRet.res, RegFile.get, sr.res, E.eval, BinOp.eval, BitVec.add_zero]
    try rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, redRet.res, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl


shrincs_block redBody := symRun {} (scut 4 27) 0x2ad0#64 40

/-- Enter the same reduction after the copy loop has loaded all four words. -/
theorem redLoaded {s : MachineState} {a : BitVec 256} (pc : s.pc = 0x2ad0#64)
    (h10 : s.getReg .x10 = wordAt a 0) (h11 : s.getReg .x11 = wordAt a 64)
    (h6 : s.getReg .x6 = wordAt a 128) (h5 : s.getReg .x5 = wordAt a 192) :
    ∃ t, Steps emuSignImage s 34 52 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a := by
  have st := sblk 4 27 redBody rfl (by decide) s pc trivial
  have st2 := symRun_sound redRet codeAt_NAT_redRet (redBody.res.toState s) rfl trivial
  refine ⟨_, st.trans st2, rfl, workJoin (resRegs rfl s) (resRegs rfl _), fun _ => rfl, ?_⟩
  simp only [abc, Result.toState_getReg, redRet.res, redBody.res, RegFile.get, E.eval, BinOp.eval,
    BitVec.reduceToNat, Nat.reduceMod, h10, h11, h6, h5]
  rfl

/- A single carry-propagating adder serves all three summands. -/
shrincs_block addBody := symRun {} NAT_CODE_addBody 0x22fc#64 40
shrincs_block callA := symRun {} (scut 42 1) 0x2b68#64 40
shrincs_block callB := symRun {} (scut 43 4) 0x2b6c#64 40
shrincs_block callC := symRun {} (fcut 0 1) 0x258c#64 40
shrincs_block lane := symRun {} (scut 47 3) 0x2b7c#64 40
shrincs_block sg0 := symRun {} NAT_CODE_sg0 0x276c#64 40
shrincs_block wide := symRun {} NAT_CODE_wideProduct 0x3474#64 40
shrincs_block product := symRun {} ((NAT_CODE_gridMid.drop 4).take 2) 0x1c64#64 40
shrincs_block midJump := symRun {} (scut 50 1) 0x2b88#64 40
shrincs_block sg1 := symRun {} NAT_CODE_gridMid 0x1c54#64 40
shrincs_block tailPrep := symRun {} (fcut 1 6) 0x2590#64 40
shrincs_block tailRem := symRun {} (scut 29 2) 0x2b34#64 40

abbrev work7 : List Reg := [.x1,.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x15]

private theorem addRun {s : MachineState} (pc : s.pc = 0x22fc#64) :
    ∃ u, Steps emuSignImage s 10 10 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s u ∧ (∀ z, u.getMem z = s.getMem z) ∧
      abc u = plus (abc s) (xyz s) ∧ u.getReg .x7 = s.getReg .x7 := by
  exact ⟨_, symRun_sound addBody codeAt_NAT_addBody s pc trivial,
    rfl, resRegs rfl s, resMem rfl s, rfl, resRegs (clob := work7) rfl s .x7 (by decide)⟩

private theorem sumsRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x2b68#64) (sp : s.getReg .x2 = e.sp)
    (m24 : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j)
    (ml : s.getMem (e.sp + 32#64) = (rx a).l)
    (mm : s.getMem (e.sp + 40#64) = (rx a).m)
    (mh : s.getMem (e.sp + 48#64) = (rx a).h)
    (hx : abc s = rx b) (hy : xyz s = rq b) (h7 : s.getReg .x7 = 135#64) :
    ∃ u, Steps emuSignImage s 28 28 u ∧ u.pc = (if j = 1 then 0x2b88#64 else 0x276c#64) ∧
      RegsPreserved work s u ∧ (∀ z, u.getMem z = s.getMem z) ∧ abc u = accum a b ∧ u.getReg .x7 = 135#64 := by
  have st := sblk 42 1 callA rfl (by decide) s pc trivial
  have ar : RegsPreserved work s (callA.res.toState s) := resRegs rfl s
  obtain ⟨u, su, pu, ru, mu, xu, u7⟩ := addRun (s := callA.res.toState s) rfl
  have u7' : u.getReg .x7 = 135#64 := u7.trans ((resRegs (clob := work7) rfl s .x7 (by decide)).trans h7)
  have r1 := workJoin ar ru
  have sp1 := (r1 .x2 (by decide)).trans sp
  change ∀ z, u.getMem z = s.getMem z at mu
  change abc u = plus (abc s) (xyz s) at xu
  have sb := sblk 43 4 callB rfl (by decide) u (by rw [pu]; change 0x2b6c#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligs, callB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp1, and_true]
    exact ⟨e.slotOk (k := 48) (by decide) (by decide), e.slotOk (k := 40) (by decide) (by decide),
      e.slotOk (k := 32) (by decide) (by decide)⟩)
  have br : RegsPreserved work u (callB.res.toState u) := resRegs rfl u
  have by' : xyz (callB.res.toState u) = rx a := by
    simp only [xyz, Result.toState_getReg, callB.res, RegFile.get, E.eval, BinOp.eval, sp1, mu, ml, mm, mh]
  obtain ⟨v, sv, pv, rv, mv, xv, v7⟩ := addRun (s := callB.res.toState u) rfl
  have v7' : v.getReg .x7 = 135#64 := v7.trans ((resRegs (clob := work7) rfl u .x7 (by decide)).trans u7')
  have r2 := workJoin r1 (workJoin br rv)
  have sp2 := (r2 .x2 (by decide)).trans sp
  change ∀ z, v.getMem z = u.getMem z at mv
  have sl := sblk 47 3 lane rfl (by decide) v (by rw [pv]; change 0x2b7c#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligs, lane.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp2, and_true]
    exact e.slotOk (k := 24) (by decide) (by decide))
  refine ⟨_, (((st.trans su).trans sb).trans sv).trans sl, ?_, workJoin r2 (resRegs rfl v),
    fun z => (mv z).trans (mu z), ?_, (resRegs (clob := work7) rfl v .x7 (by decide)).trans v7'⟩
  · simp only [Result.toState_pc, lane.res, E.eval, BinOp.eval, CmpOp.eval, sp2, mv, mu, m24]
    clear * - hj; revert j; decide
  · change abc v = _
    rw [xv, by']
    change plus (abc u) _ = _
    rw [xu, hx, hy]
    rfl

theorem finalRun {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x258c#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, Steps emuSignImage s 26 29 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := fblk 0 1 callC rfl (by decide) s pc trivial
  have cr : RegsPreserved work s (callC.res.toState s) := resRegs rfl s
  obtain ⟨u, su, pu, ru, mu, xu, -⟩ := addRun (s := callC.res.toState s) rfl
  have r1 := workJoin cr ru
  have sp1 := (r1 .x2 (by decide)).trans sp
  change ∀ z, u.getMem z = s.getMem z at mu
  change abc u = plus (abc s) (xyz s) at xu
  have s2 := fblk 1 6 tailPrep rfl (by decide) u (by rw [pu]; change 0x2590#64 &&& ~~~1#64 = _; decide) (by
    simp only [Result.obligs, tailPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp1, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  have r2 : RegsPreserved work u (tailPrep.res.toState u) := resRegs rfl u
  have s3 := sblk 29 2 tailRem rfl (by decide) (tailPrep.res.toState u) rfl trivial
  have s4 := symRun_sound redRet codeAt_NAT_redRet (tailRem.res.toState (tailPrep.res.toState u)) rfl trivial
  refine ⟨_, (((st.trans su).trans s2).trans s3).trans s4, ?_, workJoin (workJoin r1 r2) (workJoin (resRegs rfl _) (resRegs rfl _)),
    fun z => mu z, toNode ?_⟩
  · change u.getMem (u.getReg .x2 + 8#64) &&& ~~~1#64 = _
    rw [sp1, mu]
  · rw [← sm_syn, ← hx, ← hy, ← xu]
    simp only [abc, Result.toState_getReg, redRet.res, tailRem.res, tailPrep.res, RegFile.get, E.eval,
      BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    rfl

theorem gridRun {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x2b88#64 else 0x276c#64) (sp : s.getReg .x2 = e.sp)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) (h7 : s.getReg .x7 = 135#64) :
    ∃ t, Steps emuSignImage s (if j = 1 then 15 else 13) (if j = 1 then 21 else 19) t ∧ t.pc = 0x258c#64 ∧ RegsPreserved work s t ∧
      (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    simp only [if_pos h]
    have sj := sblk 50 1 midJump rfl (by decide) s pc trivial
    let z := midJump.res.toState s
    have sp' : z.getReg .x2 = e.sp := sp
    have hi' : z.getMem (e.sp + 64#64) = (rq a).m := hi
    have st := symRun_sound sg1 codeAt_NAT_gridMid z rfl (by
      simp only [Result.obligs, sg1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp', and_true]
      exact e.slotOk (k := 64) (by decide) (by decide))
    have sx := symRun_sound wide codeAt_NAT_wideProduct (sg1.res.toState z) rfl trivial
    refine ⟨_, (sj.trans st).trans sx, rfl, workJoin (workJoin (resRegs rfl s) (resRegs rfl _)) (resRegs rfl _), fun _ => rfl, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, wide.res, sg1.res, RegFile.get, E.eval, BinOp.eval, sp', hi']; rfl
  · rename_i h
    simp only [if_neg h]
    have st := symRun_sound sg0 codeAt_NAT_sg0 s pc (by
      simp only [Result.obligs, sg0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
      exact e.slotOk (k := 56) (by decide) (by decide))
    have st' := symRun_sound product (codeAt_NAT_gridMid.piece 4 2 (by decide)) (sg0.res.toState s) rfl trivial
    have sx := symRun_sound wide codeAt_NAT_wideProduct (product.res.toState (sg0.res.toState s)) rfl trivial
    refine ⟨_, (st.trans st').trans sx, rfl, workJoin (workJoin (resRegs rfl s) (resRegs rfl _)) (resRegs rfl _), fun _ => rfl, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, wide.res, product.res, sg0.res, RegFile.get, E.eval, BinOp.eval, sp, lo, h7]; rfl

structure Saved (e : Frame) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

theorem accumRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x2b68#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) (h7 : s.getReg .x7 = 135#64) :
    ∃ t, Steps emuSignImage s (28 + (if j = 1 then 15 else 13) + 26) (28 + (if j = 1 then 21 else 19) + 29) t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  obtain ⟨u, st, up, ur, um, ux, u7⟩ := sumsRun hj pc sp mem.lane mem.l mem.m mem.h hx hy h7
  obtain ⟨v, st2, vp, vr, vm, vx, vy⟩ := gridRun up ((ur _ (by decide)).trans sp)
    ((um _).trans mem.ql) ((um _).trans mem.qm) u7
  obtain ⟨t, st3, tp, tr, tm, tn⟩ := finalRun vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, (st.trans st2).trans st3, ?_, (ur.trans vr (by decide) (by decide) (c := work)).trans tr (by decide) (by decide),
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

shrincs_block ma1 := symRun {} (ccut28 4 3) 0x1fe8#64 40
shrincs_block maBranch := symRun {} (mcut 0 1) 0x18fc#64 40
shrincs_block ma2 := symRun {} (mcut 1 5) 0x1900#64 40
shrincs_block ma3 := symRun {} (mcut 6 2) 0x1914#64 40
shrincs_block maAdd := symRun {} (zcut 0 3) 0x2194#64 40
shrincs_block ma4 := symRun {} (ccut28 7 2) 0x1ff4#64 40

theorem maskTail {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x1900#64)
    (v5 : v.getReg .x20 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 12 ∧ Steps emuSignImage v n n z ∧ z.pc = 0x21d8#64 ∧ RegsPreserved rowMaskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x26 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := mblk 1 5 ma2 rfl (by decide) v vp (by simp [Result.obligs, ma2.res, Oblig.all])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved rowMaskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x1914#64 else 0x1ff4#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w5 : w.getReg .x20 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact countDigits ⟨t,ht⟩
  clear_value w
  split at wp
  · rename_i h
    have sl := mblk 6 2 ma3 rfl (by decide) w wp (by simp [Result.obligs, ma3.res, Oblig.all])
    let x := ma3.res.toState w
    have sx := zblk 0 3 maAdd rfl (by decide) x rfl trivial
    let y := maAdd.res.toState x
    have sy := cblk28 7 2 ma4 rfl (by decide) y rfl trivial
    have rx : RegsPreserved rowMaskRegs w x := resRegs rfl w
    have ry : RegsPreserved rowMaskRegs x y := resRegs rfl x
    refine ⟨_, 12, by decide, ((st2.trans sl).trans sx).trans sy, rfl,
      rowMaskJoin (rowMaskJoin (rowMaskJoin wr rx) ry) (resRegs rfl y),
      fun z => wm z, ?_⟩
    · simp only [y, x, Result.toState_getReg, ma3.res, maAdd.res, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := cblk28 7 2 ma4 rfl (by decide) w wp (by simp [Result.obligs, ma4.res, Oblig.all])
    refine ⟨_, 7, by decide, st2.trans sl, ?_, rowMaskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x1fe8#64)
    (u5 : u.getReg .x20 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r-2)) :
    ∃ z n, n ≤ 16 ∧ Steps emuSignImage u n n z ∧ z.pc = 0x21d8#64 ∧ RegsPreserved rowMaskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x26 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := cblk28 4 3 ma1 rfl (by decide) u up (by simp [Result.obligs, ma1.res, Oblig.all])
  let a := ma1.res.toState u
  have stB := mblk 0 1 maBranch rfl (by decide) a rfl trivial
  set v := maBranch.res.toState a with hv
  have vr : RegsPreserved rowMaskRegs u v := rowMaskJoin (resRegs (r := ma1.res) rfl u) (resRegs rfl a)
  have vm : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
  have vp : v.pc = if smRest r < 2 then 0x21d8#64 else 0x1900#64 := by
    simp only [hv, a, maBranch.res, Result.toState_getReg, RegFile.get, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    refine ⟨v, 4, by decide, st1.trans stB, vp, vr, vm, ?_⟩
    rw [decide_eq_true (maskFew t _ few)]
    simp only [hv, a, maBranch.res, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr few; revert r; decide +kernel
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 ((r-2)%4) := by
    simp only [hv, a, maBranch.res, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v5 : v.getReg .x20 = BitVec.ofNat 64 t := u5
  clear_value v
  obtain ⟨z,n,hn,st,zp,zr,zm,z5⟩ := maskTail hr ht vp v5 v6 few
  exact ⟨z,4+n,by omega,(st1.trans stB).trans st,zp,rowMaskJoin vr zr,fun a => (zm a).trans (vm a),z5⟩


end ShrincsGolfCandidate.S2769.Machine.SgRow
